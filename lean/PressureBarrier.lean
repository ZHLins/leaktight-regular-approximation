import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/- The critical exponent for a uniform bound on weighted inverse branches. -/
open MeasureTheory Set
noncomputable section
namespace PressureBarrier

structure Pair where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ap : 0 < a
  bp : 0 < b
  al : a < 1
  bl : b < 1
  intervalA : ∀ x ∈ Icc (0:ℝ) 1, a*x+c ∈ Icc (0:ℝ) 1
  intervalB : ∀ x ∈ Icc (0:ℝ) 1, b*x+d ∈ Icc (0:ℝ) 1

variable (P : Pair) (t : ℝ)

/-- Zero extension off [0,1]. The two translations are arbitrary. -/
def transfer : ℕ → ℝ → ℝ
  | 0 => (Icc 0 1).indicator (fun _ => 1)
  | n+1 => fun x => P.a^t * transfer n ((x-P.c)/P.a) +
                     P.b^t * transfer n ((x-P.d)/P.b)

theorem support (n : ℕ) (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : transfer P t n x = 0 := by
  induction n generalizing x with
  | zero => exact indicator_of_notMem hx _
  | succ n ih =>
    have ha : (x-P.c)/P.a ∉ Icc (0:ℝ) 1 := by
      intro z
      have e := P.intervalA _ z
      rw [mul_div_cancel₀ _ P.ap.ne', sub_add_cancel] at e
      exact hx e
    have hb : (x-P.d)/P.b ∉ Icc (0:ℝ) 1 := by
      intro z
      have e := P.intervalB _ z
      rw [mul_div_cancel₀ _ P.bp.ne', sub_add_cancel] at e
      exact hx e
    simp only [transfer, ih _ ha, ih _ hb, mul_zero,mul_zero,add_zero]

theorem mass (n : ℕ) (c h : ℝ) (hh : 0 < h) :
    Integrable (fun z => transfer P t n ((z-c)/h)) volume ∧
    (∫ z : ℝ, transfer P t n ((z-c)/h)) = h*(P.a^(t+1)+P.b^(t+1))^n := by
  induction n generalizing c h with
  | zero =>
    have f : (fun z : ℝ => transfer P t 0 ((z-c)/h)) =
        (Icc c (c+h)).indicator (fun _ => (1:ℝ)) := by
      funext z
      have e : (z-c)/h ∈ Icc (0:ℝ) 1 ↔ z ∈ Icc c (c+h) := by
        rw [mem_Icc,mem_Icc,le_div_iff₀ hh,div_le_iff₀ hh]
        constructor <;> intro w <;> constructor <;> linarith [w.1,w.2]
      simp only [transfer,indicator,e]
    change Integrable _ volume ∧ (∫ z, (fun z : ℝ => transfer P t 0 ((z-c)/h)) z) = _
    rw [f]
    constructor
    · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
    · rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
      simp [max_eq_left hh.le]
  | succ n ih =>
    obtain ⟨a,aa⟩ := ih (c+h*P.c) (h*P.a) (mul_pos hh P.ap)
    obtain ⟨b,bb⟩ := ih (c+h*P.d) (h*P.b) (mul_pos hh P.bp)
    have e (z u r : ℝ) (hr : 0 < r) : ((z-c)/h-u)/r = (z-(c+h*u))/(h*r) := by
      field_simp; ring
    simp only [transfer,e _ _ _ P.ap,e _ _ _ P.bp]
    refine ⟨(a.const_mul _).add (b.const_mul _),?_⟩
    rw [integral_add (a.const_mul _) (b.const_mul _), integral_const_mul,integral_const_mul,
      aa,bb,pow_succ,Real.rpow_add P.ap,Real.rpow_add P.bp,Real.rpow_one,Real.rpow_one]
    ring

theorem barrier {s κ : ℝ} {n : ℕ} (hs : 0 < s) (pressure : P.a^s+P.b^s=1)
    (ht : 0 < t) (hn : n ≠ 0) (hk : κ < 1)
    (uniform : ∀ z ∈ Icc (0:ℝ) 1, transfer P t n z ≤ κ) :
    s-1 < t ∧ (s-1)/s < t/(1+t) := by
  obtain ⟨a,aa⟩ := mass P t n 0 1 one_pos
  simp only [sub_zero,div_one,one_mul] at a aa
  let g := (Icc (0:ℝ) 1).indicator (fun _ => κ)
  have b : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have ub : transfer P t n ≤ g := by
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [show g x = κ from indicator_of_mem hx _]; exact uniform x hx
    · rw [support P t n x hx,show g x = 0 from indicator_of_notMem hx _]
  have hi := integral_mono a b ub
  unfold g at hi
  rw [aa, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc] at hi
  norm_num at hi
  have sm := (pow_lt_one_iff_of_nonneg
    (add_nonneg (Real.rpow_nonneg P.ap.le _) (Real.rpow_nonneg P.bp.le _)) hn).mp
    (hi.trans_lt hk)
  have l : s-1 < t := by
    by_contra! h
    have e := Real.rpow_le_rpow_of_exponent_ge P.ap P.al.le (show t+1 ≤ s by linarith)
    have e' := Real.rpow_le_rpow_of_exponent_ge P.bp P.bl.le (show t+1 ≤ s by linarith)
    linarith
  exact ⟨l, (div_lt_div_iff₀ hs (by positivity)).mpr (by linarith)⟩

theorem unique_pressure {A : Type} [Fintype A] (r : A → ℝ) (ρ : ℝ)
    (ha : 2 ≤ Fintype.card A) (hp : ∀ d, 0 < r d)
    (bound : ∀ d, r d ≤ ρ) (hs : ρ < 1) :
    ∃! t : ℝ, 0 < t ∧ ∑ d, r d ^ t = 1 := by
  have ne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have sz : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast ha
  have a0 : 0 < (Fintype.card A:ℝ) := by linarith
  have anti : StrictAnti (fun t : ℝ => ∑ d, r d ^ t) := by
    intro x y h
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun d _ =>
      Real.rpow_lt_rpow_of_exponent_gt (hp d) ((bound d).trans_lt hs) h)
  have cont : Continuous (fun t : ℝ => ∑ d, r d ^ t) := by
    apply continuous_finsetSum
    intro d _
    change Continuous (fun t : ℝ => r d ^ t)
    simp_rw [Real.rpow_def_of_pos (hp d)]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr a0) hs
  have left : (1:ℝ) < ∑ d, (r d)^(0:ℝ) := by
    simp only [Real.rpow_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    linarith
  have right : (∑ d, (r d)^(n:ℝ)) ≤ 1 := by
    apply le_trans (b:=∑ _d : A, ρ^n)
    · exact Finset.sum_le_sum (fun d _ => by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (hp d).le (bound d) n)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
    exact ((lt_div_iff₀ a0).mp hn).le
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ n by positivity)
    cont.continuousOn (show (1:ℝ) ∈ Icc _ _ from ⟨right,left.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,eq⟩,?_⟩
  · intro e
    exact left.ne (e.symm ▸ eq).symm
  · intro z h
    exact anti.injective (h.2.trans eq.symm)

end PressureBarrier
end

/-! Reproducibility checks. -/
namespace PressureBarrierChecks
theorem pureControl (p : Prop) (hp : p) : p := hp
theorem extControl (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem choiceControl {α : Type} (h : Nonempty α) : Nonempty α := ⟨Classical.choice h⟩
theorem funControl {α : Type} (f g : α → α) (h : ∀ x, f x = g x) : f = g := funext h
end PressureBarrierChecks

#print axioms PressureBarrierChecks.pureControl
#print axioms PressureBarrierChecks.extControl
#print axioms PressureBarrierChecks.choiceControl
#print axioms PressureBarrierChecks.funControl
#check PressureBarrier.barrier
#check PressureBarrier.unique_pressure
#print axioms PressureBarrier.barrier
#print axioms PressureBarrier.unique_pressure
