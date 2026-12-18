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

/- Finite-state separation. The machine may behave arbitrarily inside the open gap. Upper and lower bounds state their constants and all quantifiers directly. -/
namespace Separation

structure Machine (A Q : Type) where
  start : Q
  step : Q → A → Q
  yes : Q → Prop

variable {A Q : Type}

noncomputable def run (F : A → ℝ → ℝ) (u : ℝ) (w : List A) : ℝ :=
  w.foldl (fun z a => F a z) u

@[simp] theorem join (F : A → ℝ → ℝ) (u : ℝ) (w v : List A) :
    run F u (w ++ v) = run F (run F u w) v := List.foldl_append

def Separates (M : Machine A Q) (F : A → ℝ → ℝ) (u x y : ℝ) : Prop :=
  ∀ w, (run F u w ≤ x → ¬M.yes (w.foldl M.step M.start)) ∧
    (x + y ≤ run F u w → M.yes (w.foldl M.step M.start))

def Lower (F : A → ℝ → ℝ) (u x b : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ y : ℝ, 0 < y → y ≤ ε →
    ∀ (S : Type) [Fintype S] (M : Machine A S), Separates M F u x y →
      c * (1/y)^b ≤ (Fintype.card S : ℝ)

def Upper (F : A → ℝ → ℝ) (u x b : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ y : ℝ, 0 < y → y ≤ 1 →
    ∃ (S : Type) (_ : Fintype S) (M : Machine A S), Separates M F u x y ∧
      (Fintype.card S : ℝ) ≤ C * (1/y)^b

def Uniform (F : A → ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ (x y : ℝ), 0 < y → y ≤ 1 →
    ∃ (S : Type) (_ : Fintype S) (M : Machine A S), Separates M F u x y ∧
      (Fintype.card S : ℝ) ≤ C * (1/y)^b

theorem Uniform.atPoint {F : A → ℝ → ℝ} {b : ℝ} (h : Uniform F b)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (x : ℝ) : Upper F u x b := by
  obtain ⟨C,hC,pf⟩ := h
  exact ⟨C,hC,pf u hu x⟩

theorem power_id {q k : ℝ} (hq : 1 < q) (hk : 1 < k) :
    q ^ (Real.log k / Real.log q) = k := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < q),
    mul_div_cancel₀ _ (Real.log_pos hq).ne', Real.exp_log (by linarith)]

theorem interpolate {F : A → ℝ → ℝ} {u x c q k : ℝ}
    (hq : 1 < q) (hk : 1 < k) (hc : 0 < c)
    (h : ∀ n : ℕ, ∀ y : ℝ, 0 < y → y * q^n ≤ 1 →
      ∀ (S : Type) [Fintype S] (M : Machine A S), Separates M F u x y →
      c * k^n ≤ (Fintype.card S : ℝ)) :
    Lower F u x (Real.log k / Real.log q) := by
  refine ⟨c/k, div_pos hc (by linarith), 1, one_pos, ?_⟩
  intro y hy hy1 S inst M hm
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((le_div_iff₀ hy).2 (by simpa)) hq
  have hu := Real.rpow_le_rpow (by positivity) hn'.le
    (div_pos (Real.log_pos hk) (Real.log_pos hq)).le
  rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ q), mul_comm (↑(n+1) : ℝ),
    Real.rpow_mul_natCast (by linarith : 0 ≤ q), power_id hq hk, pow_succ] at hu
  have hk0 : 0 < k := by linarith
  calc
    _ ≤ c / k * (k^n * k) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = c * k^n := by field_simp
    _ ≤ _ := h n y hy (by rw [mul_comm]; exact (le_div_iff₀ hy).1 hn) S M hm

variable {D : Type} [Fintype D] [DecidableEq D]

def words (D : Type) [Fintype D] [DecidableEq D] : ℕ → Finset (List D)
  | 0 => {[]}
  | n+1 => (Finset.univ ×ˢ words D n).image (fun dw => dw.2 ++ [dw.1])

theorem size_word {n : ℕ} {w : List D} (h : w ∈ words D n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    obtain ⟨⟨d,v⟩,hv,rfl⟩ := Finset.mem_image.mp h
    simp [ih (Finset.mem_product.mp hv).2]

structure Digits (D : Type) where
  p : ℕ
  q : ℕ
  digit : D → ℕ
  pos : 0 < p
  lt : p < q
  cop : q.Coprime p
  sep : ∀ i j, digit i % q = digit j % q → i = j

namespace Digits
variable (B : Digits D)

noncomputable def f (d : D) (x : ℝ) := (B.p * x + B.digit d) / B.q
noncomputable def inv (d : D) (x : ℝ) := (B.q * x - B.digit d) / B.p
noncomputable def back (w : List D) (x : ℝ) := w.foldr B.inv x
def code : List D → ℕ
  | [] => 0
  | d::v => B.p^v.length * B.digit d + B.q * code v

theorem pp : (0:ℝ) < B.p := by exact_mod_cast B.pos
theorem qq : (1:ℝ) < B.q := by exact_mod_cast (show 1 < B.q from lt_of_le_of_lt B.pos B.lt)
theorem qp : (0:ℝ) < B.q := lt_trans zero_lt_one B.qq
theorem contract : (B.p:ℝ) / B.q < 1 := by
  rw [div_lt_one B.qp]; exact_mod_cast B.lt

theorem inj {w v : List D} (hl : w.length = v.length) (he : B.code w = B.code v) : w = v := by
  induction w generalizing v with
  | nil => simpa using hl.symm
  | cons d w ih =>
    cases v with
    | nil => simp at hl
    | cons e v =>
      have h : w.length = v.length := by simpa using hl
      rw [code, code, ← h] at he
      have hh : B.q * B.code w ≡ B.q * B.code v [MOD B.q] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
      have hd := B.sep d e (Nat.ModEq.cancel_left_of_coprime (B.cop.pow_right w.length)
        (hh.add_right_cancel (congrArg (· % B.q) he)))
      subst e
      have hc := Nat.eq_of_mul_eq_mul_left (B.pos.trans B.lt) (Nat.add_left_cancel he)
      rw [ih h hc]

theorem forward (u : ℝ) (w : List D) :
    (B.q:ℝ)^w.length * run B.f u w = (B.p:ℝ)^w.length * u + B.code w := by
  induction w generalizing u with
  | nil => simp [run, code]
  | cons d w ih =>
    change _ * run B.f (B.f d u) w = _
    rw [List.length_cons, pow_succ, pow_succ, code]
    push_cast
    rw [mul_right_comm, ih, f]
    have h := B.qp
    field_simp
    ring

theorem backward (x : ℝ) (w : List D) :
    (B.p:ℝ)^w.length * B.back w x + B.code w = (B.q:ℝ)^w.length * x := by
  induction w with
  | nil => simp [back,code]
  | cons d w ih =>
    change _ * B.inv d (B.back w x) + _ = _
    rw [List.length_cons, pow_succ, pow_succ, code, inv]
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ B.pp.ne']
    linear_combination (B.q:ℝ) * ih

noncomputable def active (H : ℝ) (n : ℕ) (x : ℝ) :=
  (words D n).filter (fun w => 0 < B.back w x ∧ B.back w x ≤ H)
noncomputable def count (H : ℝ) (n : ℕ) (x : ℝ) : ℝ := (B.active H n x).card

theorem recursion (H : ℝ) (n : ℕ) (x : ℝ) :
    B.count H (n+1) x = ∑ d : D, B.count H n (B.inv d x) := by
  simp only [count, active, ← Finset.sum_boole, words]
  rw [Finset.sum_image, Finset.sum_product]
  · simp only [back, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rfl
  · intro a _ b _ eq
    have eq' := congrArg List.reverse eq
    simp at eq'
    exact Prod.ext eq'.1 eq'.2

/- Reachability and packing. Pick a prefix just below each inverse cut. Two distinct codes cannot share a machine state. -/

def Covers (H : ℝ) := ∀ x : ℝ, 0 ≤ x → x ≤ H →
  ∃ d : D, 0 ≤ B.inv d x ∧ B.inv d x ≤ H

theorem dense {H : ℝ} (cov : B.Covers H) (u : ℝ) (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hH : x ≤ H) :
    ∃ w, |run B.f u w - x| ≤ ((B.p:ℝ)/B.q)^n * (|u|+H) := by
  induction n generalizing x with
  | zero =>
    refine ⟨[], ?_⟩
    change |u-x| ≤ _
    rw [pow_zero,one_mul]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hx]; gcongr)
  | succ n ih =>
    obtain ⟨d, hd, hd'⟩ := cov x hx hH
    obtain ⟨w, hw⟩ := ih _ hd hd'
    refine ⟨w ++ [d], ?_⟩
    rw [join]
    change |B.f d (run B.f u w) - x| ≤ _
    have hp := B.pp
    have hq := B.qp
    have eq : B.f d (run B.f u w) - x = B.p / (B.q:ℝ) * (run B.f u w - B.inv d x) := by
      unfold f inv
      field_simp
      ring
    rw [eq, abs_mul, abs_of_pos (div_pos hp hq), pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (div_pos hp hq).le

theorem below {H : ℝ} (cov : B.Covers H) (u : ℝ) {x δ : ℝ}
    (hx : 0 < x) (hH : x ≤ H) (hd : 0 < δ) :
    ∃ w, run B.f u w ≤ x ∧ x - δ ≤ run B.f u w := by
  let r := min x δ / 2
  have hr : 0 < r := by unfold r; positivity
  have hx' : 2*r ≤ x := by unfold r; linarith [min_le_left x δ]
  have hd' : 2*r ≤ δ := by unfold r; linarith [min_le_right x δ]
  have hh : 0 < |u| + H := by linarith [abs_nonneg u]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hh) B.contract
  obtain ⟨w, hw⟩ := B.dense cov u n (x-r) (by linarith) (by linarith)
  obtain ⟨l,h⟩ := abs_lt.mp (hw.trans_lt ((lt_div_iff₀ hh).mp hn))
  exact ⟨w, by constructor <;> linarith⟩

theorem packing {H u x y : ℝ} (cov : B.Covers H) (n : ℕ)
    (hy : y * (B.q:ℝ)^n ≤ 1/2) [Fintype Q] (M : Machine D Q)
    (hm : Separates M B.f u x y) :
    B.count H n x ≤ (Fintype.card Q : ℝ) := by
  let T := B.active H n x
  have hp := pow_pos B.pp n
  have hq := pow_pos B.qp n
  have len (w : T) : w.val.length = n := size_word (Finset.mem_filter.mp w.property).1
  have find (w : T) : ∃ a, run B.f u a ≤ B.back w.val x ∧
      B.back w.val x - (1/2)/(B.p:ℝ)^n ≤ run B.f u a := by
    have h := (Finset.mem_filter.mp w.property).2
    exact B.below cov u h.1 h.2 (by positivity)
  choose pre hpre using find
  let state := fun w : T => (pre w).foldl M.step M.start
  have dis (w v : T) (lt : B.code v.val < B.code w.val) : state w ≠ state v := by
    intro eq
    have a := B.backward x w.val
    have b := B.backward x v.val
    have c := B.forward (run B.f u (pre w)) w.val
    have d := B.forward (run B.f u (pre v)) w.val
    rw [len w] at a c d
    rw [len v] at b
    have lo : run B.f u (pre w ++ w.val) ≤ x := by
      rw [join]
      apply le_of_mul_le_mul_left _ hq
      linarith [mul_le_mul_of_nonneg_left (hpre w).1 hp.le]
    have hi : x+y ≤ run B.f u (pre v ++ w.val) := by
      rw [join]
      apply le_of_mul_le_mul_left _ hq
      have he : (B.code v.val : ℝ)+1 ≤ B.code w.val := by exact_mod_cast lt
      have hh := mul_le_mul_of_nonneg_left (hpre v).2 hp.le
      rw [mul_sub, mul_div_cancel₀ _ hp.ne'] at hh
      linarith
    have no := (hm _).1 lo
    have yes := (hm _).2 hi
    unfold state at eq
    rw [List.foldl_append, eq] at no
    rw [List.foldl_append] at yes
    exact no yes
  have injS : Function.Injective state := by
    intro w v h
    rcases lt_trichotomy (B.code v.val) (B.code w.val) with lt | eq | gt
    · exact (dis w v lt h).elim
    · exact Subtype.ext (B.inj ((len w).trans (len v).symm) eq.symm)
    · exact (dis v w gt h.symm).elim
  have card := Fintype.card_le_of_injective state injS
  rw [Fintype.card_coe] at card
  unfold count
  exact_mod_cast card

theorem lower_of_counts {H x c k : ℝ} (cov : B.Covers H) (hk : 1 < k)
    (hc : 0 < c) (hcw : ∀ n : ℕ, c*k^n ≤ B.count H n x) (u : ℝ) :
    Lower B.f u x (Real.log k / Real.log B.q) := by
  have hk0 : 0 < k := by linarith
  apply interpolate B.qq hk (div_pos hc hk0)
  intro n y hy0 hy S inst M hm
  cases n with
  | zero =>
    have : Nonempty S := ⟨M.start⟩
    have h1 : c ≤ 1 := by
      have h0 := hcw 0
      simp only [count,active,words,pow_zero,mul_one] at h0
      refine h0.trans ?_
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_singleton _).le
    rw [pow_zero, mul_one]
    exact (div_le_self hc.le hk.le).trans (h1.trans (by exact_mod_cast Fintype.card_pos))
  | succ n =>
    rw [pow_succ, mul_comm (k^n), ← mul_assoc, div_mul_cancel₀ _ hk0.ne']
    apply (hcw n).trans
    apply B.packing cov n _ M hm
    have h2 : (2:ℝ) ≤ B.q := by
      exact_mod_cast (show 2 ≤ B.q from lt_of_le_of_lt B.pos B.lt)
    rw [pow_succ, ← mul_assoc] at hy
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ y * (B.q:ℝ)^n from by positivity)]
end Digits

theorem transport {F : A → ℝ → ℝ} {G : D → ℝ → ℝ}
    (blk : D → List A) (c h u x b : ℝ) (hh : 0 < h)
    (matchF : ∀ d z, run F (c + h*z) (blk d) = c + h*G d z)
    (lower : Lower G u x b) :
    Lower F (c+h*u) (c+h*x) b := by
  obtain ⟨C, hC, ε, hε, proof⟩ := lower
  refine ⟨C*h^b, by positivity, ε*h, by positivity, ?_⟩
  intro y hy hyε S inst M hm
  let N : Machine D S := ⟨M.start, fun s d => (blk d).foldl M.step s, M.yes⟩
  have eq (w : List D) (z : ℝ) : run F (c+h*z) (w.flatMap blk) = c+h*run G z w := by
    induction w generalizing z with
    | nil => rfl
    | cons d w ih =>
      rw [List.flatMap_cons, join, matchF, ih]; rfl
  have runeq (w : List D) (s : S) :
      (w.flatMap blk).foldl M.step s = w.foldl N.step s := by
    induction w generalizing s with
    | nil => rfl
    | cons d w ih => rw [List.flatMap_cons,List.foldl_append,ih]; rfl
  have valid : Separates N G u x (y/h) := by
    intro w
    have a := hm (w.flatMap blk)
    rw [eq,runeq] at a
    constructor
    · intro low
      exact a.1 (by gcongr)
    · intro high
      apply a.2
      have z := mul_le_mul_of_nonneg_left high hh.le
      rw [mul_add, mul_div_cancel₀ _ hh.ne'] at z
      linarith
  have r := proof (y/h) (div_pos hy hh) ((div_le_iff₀ hh).2 hyε) S N valid
  rw [mul_assoc, ← Real.mul_rpow hh.le (by positivity), show h * (1/y) = 1/(y/h) by field_simp]
  exact r

noncomputable def binary (d : Bool) (x : ℝ) : ℝ :=
  if d then (361*x + 69/4)/384 else (16*x+3/4)/19

noncomputable def star : ℝ := 30165/92416

/- Integer lower certificates. Each nonzero row must lie strictly above zero. The index of every actual preimage lies in the checked inclusive range. -/

namespace Weight

def lo (a : Array ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => a.getD i 0
  | n+1 => min (a.getD (i+n+1) 0) (lo a i n)

theorem lo_le (a : Array ℕ) {i j n : ℕ} (h : i ≤ j) (g : j ≤ i+n) :
    lo a i n ≤ a.getD j 0 := by
  induction n with
  | zero => rw [show j = i by omega, lo]
  | succ n ih =>
    rw [lo]
    by_cases e : j = i+n+1
    · rw [e]; exact min_le_left _ _
    exact (min_le_right _ _).trans (ih (by omega))

structure Mesh where
  s : ℕ
  t : ℕ
  k : ℕ
  a : Array ℕ
  hs : 0 < s
  ht : 0 < t
  hk : 0 < k

variable (m : Mesh)
noncomputable def idx (x : ℝ) := ⌊(m.s:ℝ)*x/m.t⌋₊
noncomputable def weight (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ idx m x < m.k then ↑(m.a.getD (idx m x) 0) else 0
noncomputable def cap : ℝ := (m.k:ℝ) * m.t / m.s

theorem wpos (x : ℝ) : 0 ≤ weight m x := by unfold weight; split <;> positivity

theorem cell (x : ℝ) (hx : 0 ≤ x) :
    (idx m x : ℝ)*m.t ≤ m.s*x ∧ m.s*x < (idx m x + 1 : ℝ)*m.t := by
  have ht : (0:ℝ) < m.t := by exact_mod_cast m.ht
  exact ⟨(le_div_iff₀ ht).1 (Nat.floor_le (by positivity)),
    (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one _)⟩

def branch (p q d j : ℕ) : ℕ :=
  if d*m.s ≤ q*j*m.t ∧ q*(j+1)*m.t ≤ d*m.s+p*m.k*m.t then
    let i := (q*j*m.t - d*m.s) / (p*m.t)
    let last := (q*(j+1)*m.t - d*m.s - 1) / (p*m.t)
    lo m.a i (last-i)
  else 0

theorem safe (p q d : ℕ) (hp : 0 < p) (hq : 0 < q) (x : ℝ) (hx : 0 ≤ x) :
    (branch m p q d (idx m x):ℝ) ≤ weight m ((q*x-d)/p) := by
  let y : ℝ := (q*x-d)/p
  let j := idx m x
  let i := idx m y
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs : (0:ℝ) < m.s := by exact_mod_cast m.hs
  have ht : (0:ℝ) < m.t := by exact_mod_cast m.ht
  have e : (p:ℝ) * (m.s*y) + d*m.s = q * (m.s*x) := by
    unfold y
    field_simp
    ring
  change (branch m p q d j : ℝ) ≤ weight m y
  unfold branch
  split
  case isFalse => rw [Nat.cast_zero]; exact wpos m _
  case isTrue h =>
    have h1 : (d:ℝ)*m.s ≤ q*j*m.t := by exact_mod_cast h.1
    have h2 : (q:ℝ)*(j+1:ℝ)*m.t ≤ d*m.s+(p:ℝ)*m.k*m.t := by exact_mod_cast h.2
    have xl : (j:ℝ)*m.t ≤ m.s*x := (cell m x hx).1
    have xr : (m.s:ℝ)*x < (j+1:ℝ)*m.t := (cell m x hx).2
    have l := mul_le_mul_of_nonneg_left xl hq'.le
    have r := mul_lt_mul_of_pos_left xr hq'
    have hy : 0 ≤ y := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos hp' hs)
      linarith
    have yl : (i:ℝ)*m.t ≤ m.s*y := (cell m y hy).1
    have yr : (m.s:ℝ)*y < (i+1:ℝ)*m.t := (cell m y hy).2
    have ll := mul_le_mul_of_nonneg_left yl hp'.le
    have rr := mul_lt_mul_of_pos_left yr hp'
    have ik : i < m.k := by
      have z : (i:ℝ) < m.k := by
        apply lt_of_mul_lt_mul_right _ (mul_pos hp' ht).le
        linarith
      exact_mod_cast z
    have t1 : q*j*m.t < d*m.s + (i+1)*(p*m.t) := by
      have z : (q:ℝ)*j*m.t < d*m.s + (i+1:ℝ)*(p*m.t:ℝ) := by linarith
      exact_mod_cast z
    have t2 : d*m.s + i*(p*m.t) < q*(j+1)*m.t := by
      have z : (d:ℝ)*m.s + (i:ℝ)*(p*m.t:ℝ) < (q:ℝ)*(j+1:ℝ)*m.t := by linarith
      exact_mod_cast z
    have pos := Nat.mul_pos hp m.ht
    have fi : (q*j*m.t - d*m.s) / (p*m.t) ≤ i :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul pos).2 (show _ < (i+1)*(p*m.t) by omega))
    have la : i ≤ (q*(j+1)*m.t - d*m.s - 1) / (p*m.t) :=
      (Nat.le_div_iff_mul_le pos).2 (by omega)
    rw [weight, ite_eq_left ⟨hy,ik⟩]
    dsimp only
    exact Nat.cast_le.mpr (lo_le m.a fi (by omega))

def checkRow {N : ℕ} (B : Digits (Fin N)) (a b j : ℕ) : Bool :=
  (m.a.getD j 0 == 0 || (0 < j && m.a.getD j 0 ≤ 10^50 &&
    a * m.a.getD j 0 ≤ b * (List.ofFn (fun d => branch m B.p B.q (B.digit d) j)).sum))

def valid {N : ℕ} (B : Digits (Fin N)) (a b : ℕ) : Bool :=
  (List.range m.k).all (checkRow m B a b)

/- Pointwise inductive comparison of the cell potential with the number of words. The vector may be supplied by any method. -/

variable {N : ℕ} (B : Digits (Fin N)) {a b : ℕ}

theorem checked (ok : valid m B a b = true) {j : ℕ} (hj : j < m.k)
    (nz : m.a.getD j 0 ≠ 0) :
    (0 < j ∧ m.a.getD j 0 ≤ 10^50) ∧
    a*m.a.getD j 0 ≤ b * ∑ d, branch m B.p B.q (B.digit d) j := by
  have h := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  simpa only [checkRow, Bool.or_eq_true, beq_iff_eq, nz, false_or, Bool.and_eq_true,
    decide_eq_true_eq, List.sum_ofFn] using h

theorem growth (ok : valid m B a b = true) (hb : 0 < b) (x : ℝ) :
    ((a:ℝ)/b) * weight m x ≤ ∑ d, weight m (B.inv d x) := by
  have nn : (0:ℝ) ≤ ∑ d, weight m (B.inv d x) := Finset.sum_nonneg (fun _ _ => wpos m _)
  by_cases pos : 0 ≤ x ∧ idx m x < m.k
  · rw [weight, ite_eq_left pos]
    by_cases nz : m.a.getD (idx m x) 0 = 0
    · rw [nz,Nat.cast_zero,mul_zero]; exact nn
    have h := (checked m B ok pos.2 nz).2
    have hh : ((a:ℝ)/b) * ↑(m.a.getD (idx m x) 0) ≤
        (∑ d, branch m B.p B.q (B.digit d) (idx m x) : ℕ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b), mul_comm _ (b:ℝ)]
      exact_mod_cast h
    apply hh.trans
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun d _ => safe m _ _ _ B.pos (B.pos.trans B.lt) x pos.1)
  · rw [weight, ite_eq_right pos,mul_zero]; exact nn

theorem counted (ok : valid m B a b = true) (hb : 0 < b) (n : ℕ) (x : ℝ) :
    weight m x / 10^50 * ((a:ℝ)/b)^n ≤ B.count (cap m) n x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, mul_one]
    have nn : 0 ≤ B.count (cap m) 0 x := Nat.cast_nonneg _
    by_cases pos : 0 ≤ x ∧ idx m x < m.k
    · rw [weight, ite_eq_left pos]
      by_cases nz : m.a.getD (idx m x) 0 = 0
      · rw [nz, Nat.cast_zero,zero_div]; exact nn
      obtain ⟨hj,hu⟩ := (checked m B ok pos.2 nz).1
      obtain ⟨l,r⟩ := cell m x pos.1
      have hs : (0:ℝ) < m.s := by exact_mod_cast m.hs
      have ht : (0:ℝ) < m.t := by exact_mod_cast m.ht
      have hx : 0 < x := pos_of_mul_pos_right
        ((mul_pos (by exact_mod_cast hj : (0:ℝ)< idx m x) ht).trans_le l) hs.le
      have hc : x ≤ cap m := by
        rw [cap,le_div_iff₀ hs,mul_comm]
        exact r.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast pos.2) ht.le)
      have h1 : (1:ℝ) ≤ B.count (cap m) 0 x := by
        have h0 : [] ∈ B.active (cap m) 0 x :=
          Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hx,hc⟩
        unfold Digits.count
        exact_mod_cast (show 1 ≤ (B.active (cap m) 0 x).card from Finset.card_pos.mpr ⟨[],h0⟩)
      apply le_trans _ h1
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<10^50),one_mul]
      exact_mod_cast hu
    · rw [weight,ite_eq_right pos,zero_div]; exact nn
  | succ n ih =>
    rw [B.recursion]
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun d _ => ih (B.inv d x)))
    rw [← Finset.sum_mul, pow_succ' ((a:ℝ)/b) n, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div,mul_comm (weight m x)]
    simp_rw [div_eq_mul_inv _ ((10:ℝ)^50)]
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right (growth m B ok hb x) (by positivity)

end Weight

/-- One decimal integer per line. The inequalities below check the parsed data. -/
def parse (s : String) : Array ℕ :=
  ((s.trimAscii.toString.splitOn "\n").map fun t => t.trimAscii.toString.toNat!).toArray

/- A finite covering test and the semantics of the binary words. -/

theorem coverDigits {D : Type} [Fintype D] [DecidableEq D] (B : Digits D)
    (L : ℕ) (H : ℝ) (h : (B.q:ℝ)*H = B.p*H + L)
    (h0 : ∃ d, B.digit d = 0)
    (next : ∀ d, B.digit d < L → ∃ e, B.digit d < B.digit e ∧
      (B.q-B.p)*(B.digit e - B.digit d) ≤ B.p * L) :
    B.Covers H := by
  intro x hx hx'
  let s := Finset.univ.filter (fun d => (B.digit d : ℝ) ≤ B.q*x)
  obtain ⟨d0,hd0⟩ := h0
  have nn : s.Nonempty := ⟨d0,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hd0]; simp; positivity⟩⟩
  obtain ⟨d,hd,great⟩ := Finset.exists_max_image s B.digit nn
  refine ⟨d,div_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hd).2) B.pp.le, ?_⟩
  unfold Digits.inv
  rw [div_le_iff₀ B.pp]
  by_cases lt : B.digit d < L
  · obtain ⟨e,gap,small⟩ := next d lt
    have he : B.q*x < (B.digit e:ℝ) := lt_of_not_ge (fun g =>
      gap.not_ge (great _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)))
    have hm : ((B.q:ℝ)-B.p)*((B.digit e:ℝ)-B.digit d) ≤ B.p*(L:ℝ) := by
      have z : (↑(B.q-B.p):ℝ)*↑(B.digit e-B.digit d) ≤ B.p*(L:ℝ) := by exact_mod_cast small
      rwa [Nat.cast_sub B.lt.le, Nat.cast_sub gap.le] at z
    have pq : (0:ℝ) < (B.q:ℝ)-B.p := sub_pos.mpr (by exact_mod_cast B.lt)
    apply le_of_mul_le_mul_left _ pq
    linarith [mul_lt_mul_of_pos_left he pq,congrArg (fun t : ℝ => (B.p:ℝ)*t) h]
  · have z : (L:ℝ) ≤ B.digit d := by exact_mod_cast le_of_not_gt lt
    linarith [mul_le_mul_of_nonneg_left hx' B.qp.le]

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
def params : List Bool → Triple
  | [] => ⟨1,0,1⟩
  | d::w =>
    let r := params w
    if d then ⟨361*r.a,23*r.a+384*r.b,384*r.c⟩
    else ⟨16*r.a,19*r.b,19*r.c⟩

theorem evaluate (w : List Bool) (u : ℝ) :
    (params w).c * (2 * (run binary u w - 1/4)) =
    (params w).a * (2*(u-1/4)) + (params w).b := by
  induction w generalizing u with
  | nil => norm_num [params,run]
  | cons d w ih =>
    change _ * (2 * (run binary (binary d u) w - 1/4)) = _
    specialize ih (binary d u)
    cases d <;> simp only [params,binary,Bool.false_eq_true,↓reduceIte] at * <;> push_cast <;>
      first | linear_combination 19 * ih | linear_combination 384 * ih

/- The three-letter restriction. Carry pairs inject two entire phase fibers into one step of the inverse recursion. -/

theorem mem_words {D : Type} [Fintype D] [DecidableEq D] (w : List D) :
    w ∈ words D w.length := by
  induction w using List.reverseRecOn with
  | nil => exact Finset.mem_singleton_self _
  | append_singleton w d ih =>
    rw [List.length_append,List.length_singleton,words]
    exact Finset.mem_image.mpr ⟨(d,w),Finset.mem_product.mpr ⟨Finset.mem_univ _,ih⟩,rfl⟩

theorem depth {D : Type} [Fintype D] [DecidableEq D] (B : Digits D)
    (H : ℝ) (n k : ℕ) (x : ℝ) :
    B.count H (n+k) x = ∑ w ∈ words D k, B.count H n (B.back w x) := by
  induction k generalizing x with
  | zero => simp [words,Digits.back]
  | succ k ih =>
    rw [← Nat.add_assoc,B.recursion,words,Finset.sum_image,Finset.sum_product]
    · simp only [ih,Digits.back,List.foldr_append,List.foldr_cons,List.foldr_nil]
    · intro a _ b _ eq
      have eq' := congrArg List.reverse eq
      simp at eq'
      exact Prod.ext eq'.1 eq'.2

namespace Three
def digit (d : Fin 3) := if d.val = 0 then 0 else if d.val = 1 then 16 else 35
def blk (d : Fin 3) : List Bool :=
  if d.val = 0 then [true,false,false] else if d.val = 1 then [false,true,false] else [false,false,true]

noncomputable def macroF (d : Fin 3) (z : ℝ) := run binary z (blk d)

def B : Digits (Fin 3) := ⟨2,3,digit,by decide,by decide,by decide,by decide⟩
noncomputable def c : ℝ := 453/1444
noncomputable def h : ℝ := 69/92416

theorem matchF (d : Fin 3) (z : ℝ) :
    run binary (c+h*z) (blk d) = c+h*B.f d z := by
  have q : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases q with rfl|rfl|rfl <;> norm_num [c,h,run,blk,binary,Digits.f,B,digit] <;> ring

theorem cover : B.Covers 35 := by
  exact coverDigits B 35 35 (by norm_num [B]) (by decide) (by decide)

def liftPair (r : Fin 3) (i : Fin 2 × Fin 35) : Fin 35 × Fin 3 :=
  let a := 2*i.2.val + i.1.val
  let d : Fin 3 := ⟨(r.val+72-a)%3,by omega⟩
  (⟨((a+digit d-r.val)/3)%35,by omega⟩,d)

set_option maxRecDepth 8000 in
theorem pairCheck : ∀ r i, r.val + 3*(liftPair r i).1.val =
    2*i.2.val+i.1.val+digit (liftPair r i).2 := by decide

theorem inject (r : Fin 3) : Function.Injective (liftPair r) := by
  intro i j he
  have a := pairCheck r i
  have b := pairCheck r j
  rw [he] at a
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem fiber (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (2:ℝ)^n ≤ ∑ k : Fin 35, B.count 35 n (x+k.val) := by
  induction n generalizing x with
  | zero =>
    have l : 1 ≤ B.count 35 0 (x + (↑(1:Fin 35).val:ℝ)) := by
      have h0 : [] ∈ B.active 35 0 (x+(↑(1:Fin 35).val:ℝ)) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_singleton_self _,?_⟩
        change 0 < x+1 ∧ x+1 ≤ 35
        constructor <;> linarith
      unfold Digits.count
      exact_mod_cast (show 1 ≤ (B.active 35 0 (x+(↑(1:Fin 35).val:ℝ))).card from
        Finset.card_pos.mpr ⟨[],h0⟩)
    rw [pow_zero]
    exact l.trans (Finset.single_le_sum (f:=fun k : Fin 35 => B.count 35 0 (x+k.val))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ 1))
  | succ n ih =>
    have lt : ⌊3*x⌋₊ < 3 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
    let r : Fin 3 := ⟨_,lt⟩
    have l : (r.val:ℝ) ≤ 3*x := Nat.floor_le (by positivity)
    have h : 3*x < (r.val:ℝ) + 1 := Nat.lt_floor_add_one _
    let y := fun e : Fin 2 => (3*x-r.val+e.val)/2
    have step (e : Fin 2) : (2:ℝ)^n ≤ ∑ k : Fin 35, B.count 35 n (y e+k.val) := by
      have e1 : (e.val:ℝ) < 2 := by exact_mod_cast e.isLt
      have e0 : (0:ℝ) ≤ e.val := Nat.cast_nonneg _
      have e2 : (e.val:ℝ) ≤ 1 := by exact_mod_cast (show e.val ≤ 1 by omega)
      exact ih (by unfold y; linarith) (by unfold y; linarith)
    let g := fun a : Fin 35 × Fin 3 => B.count 35 n (B.inv a.2 (x+a.1.val))
    let f := fun a : Fin 2 × Fin 35 => B.count 35 n (y a.1+a.2.val)
    calc
      _ = ∑ _e : Fin 2, (2:ℝ)^n := by simp [pow_succ',two_mul]
      _ ≤ ∑ i : Fin 2 × Fin 35, f i := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum (fun i _ => step i)
      _ ≤ ∑ j : Fin 35 × Fin 3, g j := by
        apply Finset.sum_le_sum_of_injOn (liftPair r) (inject r).injOn (Finset.subset_univ _)
        · intro i _
          have e : (r.val:ℝ) + 3*(liftPair r i).1.val =
              2*(i.2.val:ℝ)+i.1.val+digit (liftPair r i).2 := by exact_mod_cast pairCheck r i
          have a : y i.1+i.2.val = B.inv (liftPair r i).2 (x+(liftPair r i).1.val) := by
            change (3*x-r.val+i.1.val)/2+i.2.val =
              (3*(x+(liftPair r i).1.val)-digit (liftPair r i).2)/2
            linarith
          unfold f g; rw [a]
        · exact fun _ _ _ => Nat.cast_nonneg _
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [g,B.recursion]

def paths : Array (List (Fin 3)) := #[[1, 2, 2, 1, 1, 2, 2, 0, 2, 1, 0, 1, 0, 2, 1, 1],
[2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 1, 0, 2, 1, 1],
[0, 1, 2, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1],
[1, 1, 0, 1, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[2, 2, 2, 2, 1, 2, 0, 0, 2, 0, 1, 1, 0, 2, 1, 1],
[0, 0, 1, 1, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1],
[2, 1, 0, 2, 0, 2, 1, 0, 2, 0, 1, 1, 0, 2, 1, 1],
[0, 2, 2, 1, 1, 2, 2, 0, 2, 1, 0, 1, 0, 2, 1, 1],
[1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1],
[2, 0, 2, 2, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 1, 1],
[0, 1, 0, 1, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[1, 1, 1, 0, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[2, 2, 0, 2, 1, 1, 0, 0, 1, 0, 1, 0, 1, 2, 1, 1],
[0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1],
[1, 0, 0, 1, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[2, 1, 1, 1, 2, 1, 2, 1, 0, 1, 0, 0, 1, 2, 1, 1],
[0, 2, 0, 1, 1, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1],
[1, 2, 1, 0, 1, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1],
[2, 0, 0, 2, 0, 2, 1, 0, 2, 0, 1, 1, 0, 2, 1, 1],
[0, 1, 1, 0, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[1, 1, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1],
[2, 2, 1, 1, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1],
[0, 0, 0, 1, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[1, 0, 1, 0, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[2, 1, 2, 1, 2, 2, 2, 1, 1, 0, 0, 0, 1, 2, 1, 1],
[0, 2, 1, 0, 1, 1, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1],
[1, 2, 2, 0, 1, 2, 2, 0, 2, 1, 0, 1, 0, 2, 1, 1],
[2, 0, 1, 1, 2, 1, 2, 1, 0, 1, 0, 0, 1, 2, 1, 1],
[0, 1, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1],
[1, 1, 0, 0, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[2, 2, 2, 1, 0, 2, 2, 0, 2, 1, 0, 1, 0, 2, 1, 1],
[0, 0, 1, 0, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 1],
[1, 0, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1],
[2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 0, 1, 2, 1, 1]]

/- An explicit word for each integer part after 16 steps. The kernel checks the length and the action of every word. -/

def path (i : Fin 35) := paths.getD i.val []
set_option maxRecDepth 8000 in
theorem pathCheck : ∀ i, (path i).length = 16 ∧
    31645+65536*i.val+B.code (path i) = 3^16*17 := by decide

theorem backPath (i : Fin 35) : B.back (path i) 17 = 31645/65536+i.val := by
  have h := B.backward 17 (path i)
  rw [(pathCheck i).1] at h
  have e : (31645:ℝ)+65536*i.val+B.code (path i) = 3^16*17 := by
    exact_mod_cast (pathCheck i).2
  change (2:ℝ)^16 * B.back (path i) 17 + B.code (path i) = (3:ℝ)^16*17 at h
  linarith

theorem fromStar (n : ℕ) : (2:ℝ)^n ≤ B.count 35 (n+16) 17 := by
  rw [depth]
  apply le_trans (fiber n (by norm_num : (0:ℝ) ≤ 31645/65536) (by norm_num))
  apply Finset.sum_le_sum_of_injOn path
  · intro i _ j _ eq
    have hh := congrArg (fun w => B.back w 17) eq
    simp only [backPath,add_right_inj] at hh
    exact Fin.ext (by exact_mod_cast hh)
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    simpa only [(pathCheck i).1] using mem_words (path i)
  · intro i _; rw [backPath]
  · exact fun _ _ _ => Nat.cast_nonneg _

/- From a synchronized phase to a sharp lower bound for the three-letter restriction. -/

theorem one_path (n : ℕ) (x : ℝ) (hx : 0 < x) (ht : x ≤ 35) :
    1 ≤ B.count 35 n x := by
  induction n generalizing x with
  | zero =>
    have h0 : [] ∈ B.active 35 0 x :=
      Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hx,ht⟩
    unfold Digits.count
    exact_mod_cast (show 1 ≤ (B.active 35 0 x).card from Finset.card_pos.mpr ⟨[],h0⟩)
  | succ n ih =>
    have next : ∃ d, 0 < B.inv d x ∧ B.inv d x ≤ 35 := by
      by_cases h1 : 3*x ≤ 70
      · exact ⟨0,by norm_num [Digits.inv,B,digit]; constructor <;> linarith⟩
      · exact ⟨2,by norm_num [Digits.inv,B,digit]; constructor <;> linarith⟩
    obtain ⟨d,lo,hi⟩ := next
    rw [B.recursion]
    exact (ih _ lo hi).trans (Finset.single_le_sum
      (f:=fun d => B.count 35 n (B.inv d x)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ d))

theorem lower17 (u : ℝ) : Lower B.f u 17 (Real.log 2 / Real.log 3) := by
  apply B.lower_of_counts cover (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<1/2^16)
  intro n
  by_cases hn : n < 16
  · apply le_trans _ (one_path n _ (by norm_num) (by norm_num))
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn.le
    linarith
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    rw [hk, Nat.add_comm, pow_add]
    exact le_trans (by norm_num; linarith : 1/(2:ℝ)^16*(2^k*2^16) ≤ 2^k) (fromStar k)

theorem push {x b : ℝ} (l : ∀ u, Lower B.f u x b) (u : ℝ) :
    Lower binary u (c+h*x) b ∧ Lower macroF u (c+h*x) b := by
  have a := transport blk c h ((u-c)/h) x b (by norm_num [h]) matchF (l _)
  have e (d : Fin 3) (z : ℝ) : run macroF (c+h*z) [d] = c+h*B.f d z := matchF d z
  have m := transport (fun d => [d]) c h ((u-c)/h) x b (by norm_num [h]) e (l _)
  rw [mul_div_cancel₀ _ (by norm_num [h] : h ≠ 0), show c+(u-c) = u by ring] at a m
  exact ⟨a,m⟩

theorem three_lower (u : ℝ) :
    Lower binary u star (Real.log 2 / Real.log 3) ∧
    Lower macroF u star (Real.log 2 / Real.log 3) := by
  have a := push lower17 u
  rwa [show c+h*17 = star by norm_num [c,h,star]] at a

def mesh : Weight.Mesh := ⟨256, 1, 8960,
  parse (include_str "data/interval.txt"), by decide, by decide, by decide⟩

/- A uniform lower bound on an interval of cuts. -/

theorem gridCheck : Weight.valid mesh B 3999 2000 = true ∧ (List.range 8960).all (fun i =>
    decide (2560 ≤ i ∧ i ≤ 6144 → 0 < mesh.a.getD i 0)) = true := by native_decide

noncomputable def e : ℝ := Real.log (3999/2000) / Real.log 3

theorem middle (u x : ℝ) (lo : 10 ≤ x) (hi : x ≤ 24) : Lower B.f u x e := by
  have box : B.Covers (Weight.cap mesh) := by
    rw [show Weight.cap mesh = 35 by change (8960:ℝ)*1/256=35; norm_num]
    exact cover
  have ll : 2560 ≤ Weight.idx mesh x := by
    change 2560 ≤ ⌊(256:ℝ)*x/1⌋₊
    exact Nat.le_floor (by push_cast; linarith)
  have rr : Weight.idx mesh x ≤ 6144 := by
    change ⌊(256:ℝ)*x/1⌋₊ ≤ 6144
    exact Nat.floor_le_of_le (by push_cast; linarith)
  have gg : Weight.idx mesh x < 8960 := by omega
  have positive : 0 < Weight.weight mesh x := by
    rw [Weight.weight,ite_eq_left ⟨by linarith,gg⟩]
    have z := of_decide_eq_true (List.all_eq_true.mp gridCheck.2 _ (List.mem_range.mpr gg))
    exact_mod_cast z ⟨ll,rr⟩
  exact B.lower_of_counts box (by norm_num : (1:ℝ)<3999/2000)
    (div_pos positive (by norm_num : (0:ℝ)<10^50))
    (fun n => Weight.counted mesh B gridCheck.1 (by decide) n x) u

theorem pull (d : Fin 3) (u x : ℝ) (l : Lower B.f u (B.inv d x) e) :
    Lower B.f u x e := by
  obtain ⟨C,hC,ε,hε,pf⟩ := l
  refine ⟨C*(2/3:ℝ)^e,by positivity, ε*2/3, by positivity, ?_⟩
  intro y hy hyε S inst M hm
  let N : Machine (Fin 3) S := ⟨M.start,M.step,fun s => M.yes (M.step s d)⟩
  have valid : Separates N B.f u (B.inv d x) (3*y/2) := by
    intro w
    have hh := hm (w++[d])
    rw [join,List.foldl_append] at hh
    change ((2*run B.f u w + digit d)/3 ≤ x → ¬N.yes _) ∧
      (x+y ≤ (2*run B.f u w + digit d)/3 → N.yes _) at hh
    change (run B.f u w ≤ (3*x-digit d)/2 → _) ∧
      ((3*x-digit d)/2+3*y/2 ≤ run B.f u w → _)
    exact ⟨fun h => hh.1 (by linarith),fun h => hh.2 (by linarith)⟩
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ)≤2/3) (by positivity),
    show (2/3:ℝ)*(1/y)=1/(3*y/2) by field_simp]
  exact pf _ (by positivity) (by linarith) S N valid

theorem extended (u x : ℝ) (lo : 0 < x) (hi : x < 35) : Lower B.f u x e := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (lt_min lo (sub_pos.mpr hi)) (by norm_num : (0:ℝ)<11))
    (by norm_num : (2:ℝ)/3<1)
  have aux (k : ℕ) (z : ℝ) (l : 10*((2:ℝ)/3)^k ≤ z)
      (r : 11*((2:ℝ)/3)^k ≤ 35-z) : Lower B.f u z e := by
    induction k generalizing z with
    | zero => rw [pow_zero] at l r; exact middle u z (by linarith) (by linarith)
    | succ k ih =>
      rw [pow_succ] at l r
      have h1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num) (n:=k)
      by_cases left : z < 10
      · apply pull 0
        change Lower B.f u ((3*z-0)/2) e
        apply ih <;> linarith
      by_cases right : z > 24
      · apply pull 2
        change Lower B.f u ((3*z-35)/2) e
        apply ih <;> linarith
      exact middle u z (by linarith) (by linarith)
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<11),lt_min_iff] at hn
  exact aux n x (by linarith [show (0:ℝ) ≤ (2/3:ℝ)^n by positivity]) (by linarith)

theorem open_interval (u x : ℝ) (lo : 453/1444 < x) (hi : x < 87/256) :
    Lower binary u x e ∧ Lower macroF u x e := by
  have m := push (x:=(x-c)/h) (fun z => extended z _
    (by unfold c h; linarith) (by unfold c h; linarith)) u
  rwa [mul_div_cancel₀ _ (by norm_num [h] : h ≠ 0), show c+(x-c) = x by ring] at m

end Three

set_option maxRecDepth 9000
set_option maxHeartbeats 8000000

namespace Eleven
def digits : Array ℕ := #[
  0, 949978046398464, 1843056366059520, 2078076976496640,
  2682643015532544, 2971155296157696, 3471941922979840, 3810741945630720,
  4031685800755200, 4310772775649280, 4600040853078016, 4871272450228224,
  5150359425122304, 5371303280246784, 5660571357675520, 5868281596477440,
  5939658332569600, 6210889929719808, 6657580503924736, 6962099037143040,
  7000188837167104, 7207899075969024, 7470269903929344, 7594872956518400,
  7801685686616064, 7997197983416320, 8259568811376640, 8467279050178560,
  8590984594063360, 8798694832865280, 8934490436009984, 9061065660825600,
  9256577957625856, 9587993740312576, 9850364568272896, 10058074807074816,
  10193870410219520, 10440526318796800, 10525286192906240, 10847373714522112,
  10950135622139904, 11377818771390464, 11553588526448640, 11739434529587200,
  11784666167115776, 11947144768389120, 12031322075693056, 12342887433895936,
  12490853558845440, 12736443675836416, 12968614528286720, 13280179886489600,
  13526835795066880, 13673736128430080, 13920392037007360, 14081649315741696,
  14231957395210240, 14464128247660544, 14857684489601024, 15169249847803904,
  15415905756381184, 15870066926551040, 16353198208974848, 16475227974270976,
  17191828298137600, 17412520426864640, 17659176335441920, 17759136887865344,
  18129120750731264, 18304830524108800, 18596468788035584, 19535059429621760,
  20002407466926080, 20193900485423104, 20372391329792000, 21778330008682496,
  23036275142426624, 23887238027018240, 24442213821317120, 25208928170359040,
  27452198749419776]
def digit (i : Fin 81) := digits.getD i.val 0
def blocks : Array (List Bool) := #[
  [true,true,true,true,false,false,false,false,false,false,false],
  [true,true,true,false,true,false,false,false,false,false,false],
  [true,true,false,true,true,false,false,false,false,false,false],
  [true,true,true,false,false,true,false,false,false,false,false],
  [true,false,true,true,true,false,false,false,false,false,false],
  [true,true,false,true,false,true,false,false,false,false,false],
  [false,true,true,true,true,false,false,false,false,false,false],
  [true,false,true,true,false,true,false,false,false,false,false],
  [true,true,false,false,true,true,false,false,false,false,false],
  [true,true,false,true,false,false,true,false,false,false,false],
  [false,true,true,true,false,true,false,false,false,false,false],
  [true,false,true,false,true,true,false,false,false,false,false],
  [true,false,true,true,false,false,true,false,false,false,false],
  [true,true,false,false,true,false,true,false,false,false,false],
  [false,true,true,false,true,true,false,false,false,false,false],
  [true,false,false,true,true,true,false,false,false,false,false],
  [false,true,true,true,false,false,true,false,false,false,false],
  [true,false,true,false,true,false,true,false,false,false,false],
  [false,true,false,true,true,true,false,false,false,false,false],
  [true,true,false,false,true,false,false,true,false,false,false],
  [false,true,true,false,true,false,true,false,false,false,false],
  [true,false,false,true,true,false,true,false,false,false,false],
  [true,false,true,false,false,true,true,false,false,false,false],
  [false,false,true,true,true,true,false,false,false,false,false],
  [true,false,true,false,true,false,false,true,false,false,false],
  [false,true,false,true,true,false,true,false,false,false,false],
  [false,true,true,false,false,true,true,false,false,false,false],
  [true,false,false,true,false,true,true,false,false,false,false],
  [false,true,true,false,true,false,false,true,false,false,false],
  [true,false,false,true,true,false,false,true,false,false,false],
  [false,false,true,true,true,false,true,false,false,false,false],
  [true,false,true,false,false,true,false,true,false,false,false],
  [false,true,false,true,false,true,true,false,false,false,false],
  [false,true,false,true,true,false,false,true,false,false,false],
  [false,true,true,false,false,true,false,true,false,false,false],
  [true,false,false,true,false,true,false,true,false,false,false],
  [false,false,true,true,false,true,true,false,false,false,false],
  [false,true,false,false,true,true,true,false,false,false,false],
  [false,false,true,true,true,false,false,true,false,false,false],
  [false,true,false,true,false,true,false,true,false,false,false],
  [true,false,true,false,false,true,false,false,true,false,false],
  [false,false,true,false,true,true,true,false,false,false,false],
  [true,false,false,true,false,false,true,true,false,false,false],
  [false,true,true,false,false,true,false,false,true,false,false],
  [false,false,true,true,false,true,false,true,false,false,false],
  [true,false,false,true,false,true,false,false,true,false,false],
  [false,true,false,false,true,true,false,true,false,false,false],
  [false,true,false,true,false,false,true,true,false,false,false],
  [false,false,false,true,true,true,true,false,false,false,false],
  [false,true,false,true,false,true,false,false,true,false,false],
  [false,false,true,false,true,true,false,true,false,false,false],
  [false,false,true,true,false,false,true,true,false,false,false],
  [false,true,false,false,true,false,true,true,false,false,false],
  [false,false,true,true,false,true,false,false,true,false,false],
  [false,true,false,false,true,true,false,false,true,false,false],
  [false,false,false,true,true,true,false,true,false,false,false],
  [false,true,false,true,false,false,true,false,true,false,false],
  [false,false,true,false,true,false,true,true,false,false,false],
  [false,false,true,false,true,true,false,false,true,false,false],
  [false,false,true,true,false,false,true,false,true,false,false],
  [false,true,false,false,true,false,true,false,true,false,false],
  [false,false,true,false,false,true,true,true,false,false,false],
  [false,false,true,false,true,false,true,false,true,false,false],
  [false,true,false,true,false,false,true,false,false,true,false],
  [false,true,false,false,true,false,false,true,true,false,false],
  [false,false,true,true,false,false,true,false,false,true,false],
  [false,true,false,false,true,false,true,false,false,true,false],
  [false,false,true,false,false,true,true,false,true,false,false],
  [false,false,true,false,true,false,false,true,true,false,false],
  [false,false,false,false,true,true,true,true,false,false,false],
  [false,false,true,false,true,false,true,false,false,true,false],
  [false,false,true,false,false,true,false,true,true,false,false],
  [false,false,true,false,false,true,true,false,false,true,false],
  [false,false,false,false,true,true,true,false,true,false,false],
  [false,false,true,false,true,false,false,true,false,true,false],
  [false,false,true,false,false,true,false,true,false,true,false],
  [false,false,true,false,true,false,false,true,false,false,true],
  [false,false,true,false,false,true,false,false,true,true,false],
  [false,false,true,false,false,true,false,true,false,false,true],
  [false,false,false,false,false,true,true,true,true,false,false],
  [false,false,false,false,false,true,true,true,false,true,false]]
def blk (i : Fin 81) := blocks.getD i.val []
def B : Digits (Fin 81) := ⟨19,81,digit, by decide, by decide, by decide, by
  decide⟩
def mesh : Weight.Mesh := ⟨2031616, 27452198749419776, 32768,
  parse (include_str "data/blocks.txt"), by decide, by decide, by decide⟩

theorem certificate : Weight.valid mesh B 1899 100 = true ∧ 0 < mesh.a.getD 17223 0 := by native_decide
end Eleven

/- Identification of the selected eleven-letter words and transport back to the original probability coordinate. -/

namespace Eleven
noncomputable def c : ℝ := 8117433201/27710023909
noncomputable def h : ℝ := 69/479893735727955968
noncomputable def X : ℝ := 7214641061036032/31

theorem actual : ∀ i : Fin 81, (blk i).length = 11 ∧ params (blk i) =
    ⟨4558990489415581696,1277674627656581120+69*digit i,19435696296982216704⟩ := by
  decide

theorem matchF (d : Fin 81) (z : ℝ) :
    run binary (c+h*z) (blk d) = c+h*B.f d z := by
  have e := evaluate (blk d) (c+h*z)
  rw [(actual d).2] at e
  change _ = c+h*((19*z + (digit d:ℝ))/81)
  norm_num [c,h] at e ⊢
  linarith

theorem cover : B.Covers (Weight.cap mesh) := by
  apply coverDigits B 27452198749419776
  · change (81:ℝ) * (32768 * 27452198749419776 / 2031616) =
      19 * (32768 * 27452198749419776 / 2031616) + 27452198749419776
    norm_num
  · exact ⟨0,by decide⟩
  · decide

theorem positive : 0 < Weight.weight mesh X := by
  have hx : Weight.idx mesh X = 17223 := by
    change ⌊(2031616:ℝ)*(7214641061036032/31)/27452198749419776⌋₊ = 17223
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
  unfold Weight.weight
  rw [hx,ite_eq_left ⟨by norm_num [X],by change 17223 < 32768; decide⟩]
  have hp := certificate.2
  exact_mod_cast hp

theorem macro_lower (u : ℝ) :
    Lower B.f u X (Real.log (1899/100) / Real.log 81) := by
  have h' := B.lower_of_counts cover (by norm_num : (1:ℝ)<1899/100)
    (div_pos positive (by norm_num : (0:ℝ)<10^50))
    (fun n => Weight.counted mesh B certificate.1 (by decide) n X) u
  exact h'

theorem binary_lower (u : ℝ) :
    Lower binary u star (Real.log (1899/100) / Real.log 81) := by
  have l := transport blk c h ((u-c)/h) X _ (by norm_num [h]) matchF (macro_lower _)
  rw [mul_div_cancel₀ _ (by norm_num [h] : h ≠ 0), show c+(u-c) = u by ring,
      show c+h*X = star by norm_num [c,h,X,star]] at l
  exact l

theorem block_lower (u : ℝ) :
    Lower (fun d z => run binary z (blk d)) u star (Real.log (1899/100) / Real.log 81) := by
  have l := transport (F:=fun d z => run binary z (blk d)) (fun d => [d]) c h ((u-c)/h) X _
    (by norm_num [h]) (fun d z => matchF d z) (macro_lower _)
  rw [mul_div_cancel₀ _ (by norm_num [h] : h ≠ 0), show c+(u-c) = u by ring,
      show c+h*X = star by norm_num [c,h,X,star]] at l
  exact l
end Eleven

/- Upper bounds. The state is a point of a finite ordered grid. A protected comparison survives the final rounding step, including equality. -/

structure System (A : Type) where
  r : A → ℝ
  b : A → ℝ
  ρ : ℝ
  pos : ∀ d, 0 < r d
  bd : ∀ d, r d ≤ ρ
  small : ρ < 1
  base : ∀ d, 0 ≤ b d
  top : ∀ d, r d + b d ≤ 1

namespace System
variable (P : System A)

noncomputable def f (d : A) (z : ℝ) := P.r d * z + P.b d
noncomputable def rev (d : A) (z : ℝ) := (z - P.b d) / P.r d
noncomputable def sl : List A → ℝ
  | [] => 1
  | d::v => P.r d * sl v

theorem sl_pos (w : List A) : 0 < P.sl w := by
  induction w with
  | nil => exact one_pos
  | cons d w ih => exact mul_pos (P.pos d) ih

theorem affine (w : List A) (a b : ℝ) :
    run P.f a w - run P.f b w = P.sl w * (a-b) := by
  induction w generalizing a b with
  | nil => simp [run,sl]
  | cons d w ih =>
    change run P.f (P.f d a) w - run P.f (P.f d b) w = _
    rw [ih,sl,f,f]; ring

theorem preserves (d : A) {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
    P.f d z ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (P.pos d).le h.1) (P.base d)
  · unfold f
    nlinarith [h.2,P.pos d,P.top d]

def Protect (t θ : ℝ) (s : Finset ℝ) :=
  ∀ (w : List A), θ < P.sl w → ∀ a ∈ Set.Icc (0:ℝ) 1,
    run P.f a w = t → a ∈ s

theorem grid (s : Finset ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : Finset ℝ, (T.card:ℝ) ≤ s.card + 1/δ + 1 ∧
    (∀ q : T, q.val ∈ Set.Icc (0:ℝ) 1) ∧
    ∃ R : ℝ → T, ∀ x ∈ Set.Icc (0:ℝ) 1,
      (R x).val ≤ x ∧ x ≤ (R x).val + δ ∧ (∀ z ∈ s, z ≤ x → z ≤ (R x).val) := by
  classical
  let n := ⌊1/δ⌋₊
  let g := (Finset.range (n+1)).image (fun i : ℕ => (i:ℝ)*δ)
  let T := (s ∪ g).filter (fun z => z ∈ Set.Icc (0:ℝ) 1)
  have card : T.card ≤ s.card + (n+1) :=
    (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _))
  have inside (q : T) := (Finset.mem_filter.mp q.property).2
  have zero : 0 ∈ T := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simp⟩)), by simp⟩
  have pick (x : ℝ) : ∃ q : T, x ∈ Set.Icc (0:ℝ) 1 →
      q.val ≤ x ∧ x ≤ q.val + δ ∧ (∀ z ∈ s, z ≤ x → z ≤ q.val) := by
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · let t := T.filter (· ≤ x)
      have ne : t.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zero,hx.1⟩⟩
      have hh := Finset.mem_filter.mp (t.max'_mem ne)
      refine ⟨⟨t.max' ne,hh.1⟩, fun _ => ⟨hh.2,?_,?_⟩⟩
      · let i := ⌊x/δ⌋₊
        have hi : i ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hd.le)
        have ll : (i:ℝ)*δ ≤ x := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg hx.1 hd.le))
        have rr := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (x/δ))
        have hgi : (i:ℝ)*δ ∈ g :=
          Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩
        have hti : (i:ℝ)*δ ∈ t := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hgi),by
            exact ⟨by positivity,ll.trans hx.2⟩⟩,ll⟩
        have cmp : (i:ℝ)*δ ≤ t.max' ne := Finset.le_max' _ _ hti
        change x ≤ t.max' ne + δ
        unfold i at cmp
        linarith
      · intro z hz hz'
        by_cases h0 : 0 ≤ z
        · exact Finset.le_max' t z (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_union.mpr (Or.inl hz),⟨h0,hz'.trans hx.2⟩⟩,hz'⟩)
        exact (le_of_not_ge h0).trans (inside ⟨_,hh.1⟩).1
    · exact ⟨⟨0,zero⟩,fun h => (hx h).elim⟩
  choose R hr using pick
  refine ⟨T,?_,inside,R,hr⟩
  have card' : (T.card:ℝ) ≤ s.card + (n+1:ℝ) := by exact_mod_cast card
  have hn : (n:ℝ) ≤ 1/δ := Nat.floor_le (by positivity)
  linarith

theorem quantize {s : Finset ℝ} {x u y θ E δ : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hy : 0 < y)
    (hd : 0 < δ) (e : θ*E = y/2) (he : 0 < E)
    (budget : δ + P.ρ*E ≤ E) (de : δ ≤ E)
    (cut : P.Protect (x+y/2) θ s) :
    ∃ (S : Type) (_ : Fintype S) (M : Machine A S), Separates M P.f u x y ∧
      (Fintype.card S : ℝ) ≤ s.card + 1/δ + 1 := by
  obtain ⟨T,card,inside,R,round⟩ := grid s hd
  let step := fun (q : T) (d : A) => R (P.f d q.val)
  let q := fun (w : List A) => (w.foldl step (R u)).val
  let t := x+y/2
  have qi (w : List A) : q w ∈ Set.Icc (0:ℝ) 1 := inside _
  have upd (w : List A) (d : A) : q (w++[d]) = (R (P.f d (q w))).val := by
    unfold q; rw [List.foldl_append]; rfl
  have err (w : List A) : q w ≤ run P.f u w ∧ run P.f u w ≤ q w + E := by
    induction w using List.reverseRecOn with
    | nil =>
      exact ⟨(round u hu).1, (round u hu).2.1.trans (add_le_add_right de _)⟩
    | append_singleton w d ih =>
      rw [upd,join]
      change _ ≤ P.f d (run P.f u w) ∧ P.f d (run P.f u w) ≤ _
      obtain ⟨lo,hi,_⟩ := round _ (P.preserves d (qi w))
      unfold f at *
      constructor
      · exact lo.trans (by gcongr; exact (P.pos d).le; exact ih.1)
      · linarith [mul_le_mul_of_nonneg_left ih.2 (P.pos d).le,
          mul_le_mul_of_nonneg_right (P.bd d) he.le]
  have preserve (v : List A) (hv : θ < P.sl v) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1)
      (hit : t ≤ run P.f z v) : t ≤ run P.f (R z).val v := by
    by_contra! h
    let r := (R z).val
    let a := r + (t-run P.f r v)/P.sl v
    have eq : run P.f a v = t := by
      have h' := P.affine v a r
      rw [show a-r = (t-run P.f r v)/P.sl v by unfold a; ring,
        mul_div_cancel₀ _ (P.sl_pos v).ne'] at h'
      linarith
    have la : r < a := lt_add_of_pos_right r (div_pos (sub_pos.mpr h) (P.sl_pos v))
    have az : a ≤ z := by
      apply le_of_sub_nonpos
      apply nonpos_of_mul_nonpos_right _ (P.sl_pos v)
      rw [← P.affine,eq]; exact sub_nonpos.mpr hit
    exact la.not_ge ((round z hz).2.2 a (cut v hv a
      ⟨(inside (R z)).1.trans la.le,az.trans hz.2⟩ eq) az)
  have good (w : List A) (v : List A) (hit : x+y ≤ run P.f (run P.f u w) v) :
      t ≤ run P.f (q w) v := by
    induction w using List.reverseRecOn generalizing v with
    | nil =>
      by_cases h : θ < P.sl v
      · exact preserve v h u hu (by change x+y ≤ run P.f u v at hit; unfold t; linarith)
      have zz := P.affine v u (q [])
      have ee : u ≤ q [] + E := (err []).2
      change x+y ≤ run P.f u v at hit
      unfold t
      linarith [mul_le_mul_of_nonneg_left ee (P.sl_pos v).le,
        mul_le_mul_of_nonneg_right (le_of_not_gt h) he.le]
    | append_singleton w d ih =>
      by_cases h : θ < P.sl v
      · rw [upd]
        apply preserve v h _ (P.preserves d (qi w))
        rw [join] at hit
        exact ih (d::v) hit
      have ee := (err (w++[d])).2
      unfold t
      linarith [P.affine v (run P.f u (w++[d])) (q (w++[d])),
        mul_le_mul_of_nonneg_left ee (P.sl_pos v).le,
        mul_le_mul_of_nonneg_right (le_of_not_gt h) he.le]
  refine ⟨T,inferInstance,⟨R u, step, fun z => t ≤ z.val⟩,?_,by simpa using card⟩
  intro w
  constructor
  · intro lo
    change ¬ x+y/2 ≤ q w
    linarith [(err w).1]
  · exact fun hi => good w [] hi

/- Construction and accounting of the finite set of protected inverse cuts. -/

variable [Fintype A]

theorem sl_last (w : List A) (d : A) : P.sl (w ++ [d]) = P.r d * P.sl w := by
  induction w with
  | nil => simp [sl]
  | cons e w ih => rw [List.cons_append,sl,ih,sl]; ring

theorem stable (w : List A) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    run P.f z w ∈ Set.Icc (0:ℝ) 1 := by
  induction w generalizing z with
  | nil => exact hz
  | cons d w ih => exact ih (P.preserves d hz)

theorem sl_le (w : List A) : P.sl w ≤ 1 := by
  induction w with
  | nil => exact le_rfl
  | cons d w ih =>
    rw [sl]
    exact (mul_le_of_le_one_right (P.pos d).le ih).trans ((P.bd d).trans P.small.le)

theorem cuts (ρ0 : 0 ≤ P.ρ) (C : ℝ → ℝ → ℝ)
    (pos : ∀ t θ, 0 < θ → 0 ≤ C t θ)
    (step : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ θ, 0 < θ → θ < 1 →
      1 + ∑ d, C (P.rev d t) (θ/P.r d) ≤ C t θ)
    (t θ : ℝ) (hθ : 0 < θ) :
    ∃ s : Finset ℝ, P.Protect t θ s ∧ (s.card:ℝ) ≤ C t θ := by
  classical
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hθ P.small
  induction n generalizing t θ with
  | zero =>
    refine ⟨∅,fun w hw => ((P.sl_le w).not_gt ?_).elim, by simpa using pos t θ hθ⟩
    rw [pow_zero] at hn
    exact hn.trans hw
  | succ n ih =>
    by_cases ht : t ∈ Set.Icc (0:ℝ) 1
    case neg =>
      refine ⟨∅,?_,by simpa using pos t θ hθ⟩
      intro w _ z hz eq
      exact (ht (eq ▸ P.stable w hz)).elim
    by_cases small : θ < 1
    case neg =>
      exact ⟨∅,fun w hw => (small (hw.trans_le (P.sl_le w))).elim,by simpa using pos t θ hθ⟩
    have recur (d : A) := ih (P.rev d t) (θ/P.r d) (div_pos hθ (P.pos d))
      ((lt_div_iff₀ (P.pos d)).2 (by
        rw [pow_succ] at hn
        exact (mul_le_mul_of_nonneg_left (P.bd d) (pow_nonneg ρ0 n)).trans_lt hn))
    choose S hS hC using recur
    let U := Finset.univ.biUnion S
    refine ⟨insert t U,?_,?_⟩
    · intro w
      induction w using List.reverseRecOn with
      | nil =>
        intro _ z _ e
        change z = t at e
        rw [e]; exact Finset.mem_insert_self _ _
      | append_singleton w d _ =>
        intro hw z hz eq
        rw [sl_last,mul_comm] at hw
        rw [join] at eq
        change P.r d * run P.f z w + P.b d = t at eq
        have hi : run P.f z w = P.rev d t := by
          rw [rev, eq_div_iff (P.pos d).ne']; linarith
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨d,Finset.mem_univ _, hS d w ((div_lt_iff₀ (P.pos d)).2 hw) z hz hi⟩)
    · have ub : U.card ≤ ∑ d, (S d).card := Finset.card_biUnion_le
      have nat : (insert t U).card ≤ 1 + ∑ d, (S d).card := by
        have z := Finset.card_insert_le t U
        omega
      apply le_trans _ (step t ht θ hθ small)
      have r : ((insert t U).card : ℝ) ≤ 1 + ∑ d, ((S d).card:ℝ) := by exact_mod_cast nat
      exact r.trans (add_le_add_right (Finset.sum_le_sum (fun d _ => hC d)) _)

/- A uniform bound has one constant shared by every initial point and every threshold. -/

theorem finish (ρ0 : 0 ≤ P.ρ)
    {C b : ℝ} (hc : 0 < C) (hb : 0 ≤ b)
    (family : ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ t : ℝ, ∃ s : Finset ℝ,
      P.Protect t (y*(1/y)^b) s ∧ (s.card:ℝ) ≤ C * (1/y)^b)
    : Uniform P.f b := by
  have hp := sub_pos.mpr P.small
  refine ⟨C+2/(1-P.ρ)+1, by positivity, ?_⟩
  intro u hu x y hy hy1
  let z := (1/y)^b
  have hz : 1 ≤ z := Real.one_le_rpow ((one_le_div hy).2 hy1) hb
  have hz' : 0 < z := by linarith
  obtain ⟨s,hs,cs⟩ := family y hy hy1 (x+y/2)
  obtain ⟨T,inst,M,hm,hcard⟩ := P.quantize hu hy
    (show 0 < (1-P.ρ)*(1/(2*z)) from by positivity)
    (show (y*z)*(1/(2*z))=y/2 by field_simp) (by positivity)
    (by linarith) (by nlinarith [show 0 < 1/(2*z) by positivity]) hs
  refine ⟨T,inst,M,hm,hcard.trans ?_⟩
  rw [show 1 / ((1-P.ρ)*(1/(2*z))) = 2/(1-P.ρ)*z by field_simp]
  change (s.card:ℝ) + _ + 1 ≤ _ * z
  change (s.card:ℝ) ≤ C*z at cs
  linarith

theorem balanced {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    (1 / (y*(1/y)^(t/(1+t))))^t = (1/y)^(t/(1+t)) := by
  have hz : 0 < 1/y := by positivity
  have e : 1 / (y*(1/y)^(t/(1+t))) = (1/y)^(1/(1+t)) := by
    rw [div_eq_iff (by positivity)]
    have a := Real.rpow_add hz (1/(1+t)) (t/(1+t))
    rw [show 1/(1+t)+t/(1+t) = 1 by field_simp,Real.rpow_one] at a
    rw [mul_left_comm _ y,← a]
    field_simp
  rw [← e.symm,← Real.rpow_mul hz.le,show 1/(1+t)*t = t/(1+t) by ring]

theorem weighted (ρ0 : 0 ≤ P.ρ)
    {t K : ℝ} (ht : 0 < t) (hk : 0 < K) (W : ℝ → ℝ)
    (nn : ∀ z, 0 ≤ W z) (cap : ∀ z, W z ≤ K)
    (sub : ∀ z ∈ Set.Icc (0:ℝ) 1,
      1 + ∑ d, W (P.rev d z) * (P.r d)^t ≤ W z)
    : Uniform P.f (t/(1+t)) := by
  apply P.finish ρ0 hk (by positivity)
  intro y hy _ z
  let C := fun a θ : ℝ => W a * (1/θ)^t
  have step (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (θ : ℝ) (hθ : 0 < θ) (lt : θ < 1) :
      1 + ∑ d, C (P.rev d a) (θ/P.r d) ≤ C a θ := by
    have h : 1 ≤ (1/θ)^t := Real.one_le_rpow ((one_le_div hθ).2 lt.le) ht.le
    have v := mul_le_mul_of_nonneg_right (sub a ha) (zero_le_one.trans h)
    rw [add_mul, one_mul, Finset.sum_mul] at v
    refine le_trans (add_le_add h (le_of_eq ?_)) v
    apply Finset.sum_congr rfl
    intro d _
    dsimp [C]
    rw [show 1/(θ/P.r d) = P.r d * (1/θ) by have h' := P.pos d; field_simp,
      Real.mul_rpow (P.pos d).le (by positivity),mul_assoc]
  obtain ⟨s,hs,cs⟩ := P.cuts ρ0 C
    (fun a θ hθ => mul_nonneg (nn a) (by positivity)) step z
    (y*(1/y)^(t/(1+t))) (by positivity)
  refine ⟨s,hs,cs.trans ?_⟩
  unfold C
  rw [balanced ht hy]
  exact mul_le_mul_of_nonneg_right (cap z) (by positivity)
end System

/- A strict finite-depth contraction gives a one-step super-solution by summing the previous levels. -/

namespace System
variable (P : System A) [Fintype A]

noncomputable def T (t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => if x ∈ Set.Icc (0:ℝ) 1 then 1 else 0
  | n+1 => fun x => if x ∈ Set.Icc (0:ℝ) 1 then
      ∑ d, T t n (P.rev d x) * (P.r d)^t else 0

theorem finite_depth {t κ : ℝ} (ht : 0 < t) (hρ : 0 ≤ P.ρ)
    (L : ℕ) (hk : κ < 1) (ch : ∀ x ∈ Set.Icc (0:ℝ) 1, P.T t L x ≤ κ) :
    Uniform P.f (t/(1+t)) := by
  let w := ∑ d, (P.r d)^t
  let V := fun x : ℝ => ∑ n ∈ Finset.range L, P.T t n x
  let c := 1-κ
  have hc : 0 < c := sub_pos.mpr hk
  have hw : 0 ≤ w := Finset.sum_nonneg (fun d _ => Real.rpow_nonneg (P.pos d).le _)
  have bd (n : ℕ) (x : ℝ) : 0 ≤ P.T t n x ∧ P.T t n x ≤ w^n := by
    induction n generalizing x with
    | zero => simp only [T,pow_zero]; split <;> norm_num
    | succ n ih =>
      simp only [T]
      split
      · refine ⟨Finset.sum_nonneg (fun d _ => mul_nonneg (ih _).1 (Real.rpow_nonneg (P.pos d).le _)),?_⟩
        rw [pow_succ]
        unfold w
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun d _ =>
          mul_le_mul_of_nonneg_right (ih _).2 (Real.rpow_nonneg (P.pos d).le _))
      · exact ⟨le_rfl,pow_nonneg hw _⟩
  let K := (∑ n ∈ Finset.range L, w^n) + 1
  have hpos : 0 < K := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun n _ => pow_nonneg hw n)) one_pos
  apply P.weighted hρ ht (div_pos hpos hc) (fun z => V z / c)
    (fun z => div_nonneg (Finset.sum_nonneg (fun i _ => (bd i z).1)) hc.le)
    (fun z => div_le_div_of_nonneg_right
      ((Finset.sum_le_sum (fun i _ => (bd i z).2)).trans (le_add_of_nonneg_right one_pos.le)) hc.le)
  intro z hz
  have id : ∑ d, V (P.rev d z) * (P.r d)^t =
      ∑ n ∈ Finset.range L, P.T t (n+1) z := by
    unfold V
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun n _ => by simp only [T,ite_eq_left hz])
  have eq := Finset.sum_range_succ' (fun n => P.T t n z) L
  rw [Finset.sum_range_succ] at eq
  have e0 : P.T t 0 z = 1 := by simp only [T,ite_eq_left hz]
  rw [e0] at eq
  have r : c + ∑ d, V (P.rev d z) * (P.r d)^t ≤ V z := by
    rw [id]; unfold c V; linarith [ch z hz]
  have f (d : A) : V (P.rev d z)/c * P.r d^t =
      (V (P.rev d z)*P.r d^t)*c⁻¹ := by rw [div_eq_mul_inv]; ring
  simp_rw [f]
  rw [← Finset.sum_mul, ← div_eq_mul_inv,le_div_iff₀ hc,add_mul,one_mul,div_mul_cancel₀ _ hc.ne']
  exact r
end System

namespace System

theorem pressure [Fintype A] (P : System A)
    {t : ℝ} (ht : 0 < t)
    (ha : 2 ≤ Fintype.card A) (sum : ∑ d, (P.r d)^t = 1)
    : Uniform P.f (t/(1+t)) := by
  have ne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a,_,small⟩ := Finset.exists_min_image Finset.univ (fun d => P.r d ^ t)
    Finset.univ_nonempty
  let K := 1 / (P.r a)^t
  have kp : 0 < K := one_div_pos.mpr (Real.rpow_pos_of_pos (P.pos a) _)
  let C := fun (_ : ℝ) (θ : ℝ) => max 0 (K*(1/θ)^t-1)
  have step (z : ℝ) (_ : z ∈ Set.Icc (0:ℝ) 1) (θ : ℝ) (hθ : 0 < θ) (s : θ < 1) :
      1 + ∑ d, C (P.rev d z) (θ/P.r d) ≤ C z θ := by
    have l : 1 ≤ (1/θ)^t := Real.one_le_rpow ((one_le_div hθ).2 s.le) ht.le
    have e (d : A) : C (P.rev d z) (θ/P.r d) = (K*(1/θ)^t)*(P.r d)^t - 1 := by
      have rm := small d (Finset.mem_univ _)
      have k : 1 ≤ K*(P.r d)^t := by
        unfold K
        rw [one_div,inv_mul_eq_div]
        exact (one_le_div (Real.rpow_pos_of_pos (P.pos a) _)).mpr rm
      dsimp only [C]
      rw [show 1/(θ/P.r d) = 1/θ*P.r d by have p := P.pos d; field_simp,
        Real.mul_rpow (by positivity) (P.pos d).le,← mul_assoc]
      exact max_eq_right (sub_nonneg.mpr (k.trans (by
        rw [mul_right_comm K ((1/θ)^t)]
        exact le_mul_of_one_le_right (by linarith) l)))
    simp_rw [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,mul_one]
    have card : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast ha
    exact le_trans (by linarith : _ ≤ K*(1/θ)^t-1) (le_max_right _ _)
  have hρ := ((P.pos a).trans_le (P.bd a)).le
  apply P.finish hρ kp (by positivity)
  intro y hy _ z
  obtain ⟨s,h,c⟩ := P.cuts hρ C (fun _ _ _ => le_max_left _ _) step z
    (y*(1/y)^(t/(1+t))) (by positivity)
  refine ⟨s,h,c.trans ?_⟩
  dsimp only [C]
  rw [balanced ht hy]
  exact max_le (by positivity) (by linarith)
end System

/- For a common rational slope the preimages at depth n share a fractional part after scaling by H * p^n. -/

namespace System
variable (P : System A) [Fintype A]
theorem lattice {p q H : ℕ} (hp : 1 < p) (hq : p < q) (hH : 0 < H)
    (r : ∀ d, P.r d = (p:ℝ)/q) (hρ : 0 ≤ P.ρ)
    (arith : ∀ d, ∃ m : ℕ, (H:ℝ)*q*P.b d = m)
    : Uniform P.f (Real.log p / Real.log q) := by
  classical
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hq1 : (1:ℝ) < q := by exact_mod_cast hp.trans hq
  have pp := zero_lt_one.trans hp1
  have pq := zero_lt_one.trans hq1
  have slopes (w : List A) : P.sl w = ((p:ℝ)/q)^w.length := by
    induction w with
    | nil => simp [sl]
    | cons d w ih => rw [sl,ih,r,List.length_cons,pow_succ']
  have trans (w : List A) (z : ℝ) : ∃ m : ℕ,
      (H:ℝ)*q^w.length * run P.f z w = (H:ℝ)*p^w.length*z + (m:ℝ) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨0,by simp [run]⟩
    | append_singleton w d ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,hj⟩ := arith d
      refine ⟨p*i + q^w.length*j,?_⟩
      rw [join,List.length_append,List.length_singleton]
      change _ * P.f d (run P.f z w) = _
      rw [f,r,pow_succ,pow_succ]
      push_cast
      rw [← hj,show (i:ℝ) = (H:ℝ)*(q:ℝ)^w.length*run P.f z w -
        (H:ℝ)*(p:ℝ)^w.length*z by linarith]
      field_simp
      ring
  let C := (H:ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  let b := Real.log p / Real.log q
  have hb : 0 < b := div_pos (Real.log_pos hp1) (Real.log_pos hq1)
  apply P.finish hρ (mul_pos hc pp) hb.le
  intro y hy hy1 t
  let L (n : ℕ) := H*p^n
  let G (n : ℕ) := (Finset.range (L n+1)).image (fun i : ℕ =>
    (Int.fract ((H:ℝ)*(q:ℝ)^n*t)+i)/(L n:ℝ))
  have has (w : List A) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1)
      (eq : run P.f z w = t) : z ∈ G w.length := by
    obtain ⟨m,hm⟩ := trans w z
    rw [eq,← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul H (p^w.length)] at hm
    let l := L w.length
    let v : ℝ := l*z
    have vl : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) hz.1
    have vr : v ≤ l := mul_le_of_le_one_right (Nat.cast_nonneg _) hz.2
    have ll : (0:ℝ) < l := by unfold l L; positivity
    have nn : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr vl
    have a : ⌊v⌋.toNat ≤ l := by
      rw [Int.toNat_le]
      have fl := (Int.floor_le v).trans vr
      exact_mod_cast fl
    refine Finset.mem_image.mpr ⟨⌊v⌋.toNat,Finset.mem_range.mpr (Nat.lt_succ_of_le a),?_⟩
    rw [← Nat.cast_pow, hm, Int.fract_add_natCast, show (↑⌊v⌋.toNat:ℝ) = ↑⌊v⌋ from by exact_mod_cast (Int.toNat_of_nonneg nn)]
    change (Int.fract v + ↑⌊v⌋) / l = z
    rw [Int.fract_add_floor, div_eq_iff ll.ne']
    exact mul_comm _ _
  have build (n : ℕ) : ∃ s : Finset ℝ,
      (∀ w : List A, w.length < n → G w.length ⊆ s) ∧ (s.card:ℝ) ≤ C*(p:ℝ)^n := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp [hc.le]⟩
    | succ n ih =>
      obtain ⟨s,hs,cs⟩ := ih
      refine ⟨s ∪ G n,?_,?_⟩
      · intro w hw
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with h|h
        · exact (hs w h).trans Finset.subset_union_left
        rw [h]; exact Finset.subset_union_right
      have cg : (G n).card ≤ L n + 1 := Finset.card_image_le.trans (Finset.card_range _).le
      have cj : ((s ∪ G n).card:ℝ) ≤ s.card + ((L n:ℝ)+1) := by
        exact_mod_cast (Finset.card_union_le s (G n)).trans (Nat.add_le_add_left cg _)
      have v : (L n:ℝ)+1 ≤ C*(p:ℝ)^n := by
        unfold L C; push_cast; linarith [one_le_pow₀ hp1.le (n:=n)]
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left hp2 (show 0 ≤ C*(p:ℝ)^n by positivity)]
  obtain ⟨n,hn,nn⟩ := exists_nat_pow_near ((one_le_div hy).2 hy1) hq1
  obtain ⟨s,hs,cs⟩ := build (n+1)
  have l : (p:ℝ)^n ≤ (1/y)^b := by
    have e := Real.rpow_le_rpow (by positivity) hn hb.le
    rw [← Real.rpow_natCast_mul pq.le,mul_comm (n:ℝ),Real.rpow_mul_natCast pq.le,
      show (q:ℝ)^b = p from power_id hq1 hp1] at e
    exact e
  have hsl : ((p:ℝ)/q)^(n+1) ≤ y*(1/y)^b := by
    have hbn : b ≤ 1 := by
      unfold b
      rw [div_le_one (Real.log_pos hq1)]
      exact Real.log_le_log pp (by exact_mod_cast hq.le)
    have z := Real.rpow_le_rpow_of_nonpos (by positivity) nn.le (sub_nonpos.mpr hbn)
    rw [Real.rpow_sub (by positivity),Real.rpow_sub (by positivity),
      Real.rpow_one,Real.rpow_one,← Real.rpow_natCast_mul pq.le,
      mul_comm (↑(n+1):ℝ),Real.rpow_mul_natCast pq.le,
      show (q:ℝ)^b = p from power_id hq1 hp1] at z
    rw [div_pow]
    exact z.trans (by rw [one_div y,div_inv_eq_mul,mul_comm])
  refine ⟨s,?_,cs.trans ?_⟩
  · intro w hw z hz eq
    rw [slopes] at hw
    apply hs w _ (has w z hz eq)
    by_contra! h
    exact hw.not_ge ((pow_le_pow_of_le_one (by positivity)
      ((div_le_one pq).2 (by exact_mod_cast hq.le)) h).trans hsl)
  · rw [pow_succ,mul_comm ((p:ℝ)^n),← mul_assoc]
    exact mul_le_mul_of_nonneg_left l (by positivity)
end System

theorem rational_upper {D : Type} [Fintype D] (F : D → ℝ → ℝ)
    (p q H : ℕ) (m : D → ℕ) (hp : 1 < p) (hq : p < q) (hH : 0 < H)
    (hm : ∀ d, H*p + m d ≤ H*q)
    (e : ∀ d z, F d z = (p:ℝ)/q * z + m d / ((H:ℝ)*q))
    : Uniform F (Real.log p / Real.log q) := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.zero_lt_of_lt hp
  have qq : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
  have HH : (0:ℝ) < H := by exact_mod_cast hH
  let T : System D := {
    ρ := (p:ℝ)/q
    r := fun _ => (p:ℝ)/q
    b := fun d => m d / ((H:ℝ)*q)
    pos := fun _ => div_pos pp qq
    bd := fun _ => le_rfl
    small := (div_lt_one qq).mpr (by exact_mod_cast hq)
    base := fun _ => by positivity
    top := fun d => by
      have l : (H:ℝ)*p + (m d:ℝ) ≤ (H:ℝ)*q := by exact_mod_cast hm d
      field_simp
      linarith
  }
  rw [show F = T.f from funext (fun d => funext (e d))]
  exact T.lattice hp hq hH (fun _ => rfl) (div_pos pp qq).le
    (fun d => ⟨m d,mul_div_cancel₀ _ (by positivity)⟩)

namespace Three
theorem three_upper : Uniform macroF (Real.log 2 / Real.log 3) := by
  apply rational_upper macroF 2 3 92416 (fun i => 28992 + 69*digit i)
    (by decide) (by decide) (by decide) (by decide) _
  intro d z
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with rfl | rfl | rfl <;> norm_num [macroF,blk,run,binary,digit] <;> ring
end Three

namespace Eleven
noncomputable def macroF (d : Fin 81) (z : ℝ) := run binary z (blk d)
def nums (d : Fin 81) := 62*19435696296982216704 + 162*(1277674627656581120+69*digit d)
theorem eleven_upper : Uniform macroF (Real.log 19 / Real.log 81) := by
  apply rational_upper macroF 19 81 (4*19435696296982216704) nums
    (by decide) (by decide) (by decide) (by decide) _
  intro d z
  have he := evaluate (blk d) z
  rw [(actual d).2] at he
  unfold macroF nums
  norm_num at he ⊢
  linarith
end Eleven

/- A super-solution on the entire probability interval, including a separate cell for 1. -/

namespace BinaryUpper

noncomputable def P : System Bool where
  r d := if d then 361/384 else 16/19
  b d := if d then 69/1536 else 3/76
  ρ := 361/384
  pos := by intro d; cases d <;> norm_num
  bd := by intro d; cases d <;> norm_num
  small := by norm_num
  base := by intro d; cases d <;> norm_num
  top := by intro d; cases d <;> norm_num

def hi (a : Array ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => a.getD i 0
  | n+1 => max (a.getD (i+n+1) 0) (hi a i n)

theorem le_hi (a : Array ℕ) {i j n : ℕ} (h : i ≤ j) (g : j ≤ i+n) :
    a.getD j 0 ≤ hi a i n := by
  induction n with
  | zero => rw [show j = i by omega, hi]
  | succ n ih =>
    rw [hi]
    by_cases e : j = i+n+1
    · rw [e]; exact le_max_left _ _
    exact (ih (by omega)).trans (le_max_right _ _)

def bound (a : Array ℕ) (p q d j : ℕ) : ℕ :=
  if q*(j+1) < d*16384 then 0 else
    let i := (q*j-d*16384)/p
    let l := (q*(j+1)-d*16384)/p
    hi a i (l-i)

def check (a : Array ℕ) : Bool :=
  (List.range 16385).all fun j =>
    a.getD j 0 ≤ 10^14 && 10^9 +
      388611009*bound a 64 76 3 j + 711980135*bound a 1444 1536 69 j ≤ 10^9 * a.getD j 0

noncomputable def ix (x : ℝ) := ⌊16384*x⌋₊
noncomputable def V (a : Array ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0:ℝ) 1 then ↑(a.getD (ix x) 0) else 0

theorem pos (a : Array ℕ) (x : ℝ) : 0 ≤ V a x := by unfold V; split <;> positivity

theorem safe (a : Array ℕ) (p q d : ℕ) (hp : 0 < p) (hq : 0 < q) (x : ℝ) (hx : 0 ≤ x) :
    V a ((q*x-d)/p) ≤ bound a p q d (ix x) := by
  let y : ℝ := (q*x-d)/p
  let j := ix x
  let i := ix y
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  change V a y ≤ bound a p q d j
  unfold V
  split
  case isFalse => positivity
  case isTrue h =>
    have xl : (j:ℝ) ≤ 16384*x := Nat.floor_le (by positivity)
    have xr : 16384*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have yl : (i:ℝ) ≤ 16384*y := Nat.floor_le (mul_nonneg (by norm_num) h.1)
    have yr : 16384*y < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have e : (p:ℝ)*y+d = q*x := by unfold y; field_simp; ring
    have t1 : q*j < d*16384+(i+1)*p := by
      have z : (q:ℝ)*j < d*16384+(i+1:ℝ)*p := by
        linarith [mul_le_mul_of_nonneg_left xl hq'.le,mul_lt_mul_of_pos_left yr hp']
      exact_mod_cast z
    have t2 : d*16384+i*p < q*(j+1) := by
      have z : (d:ℝ)*16384+(i:ℝ)*p < (q:ℝ)*(j+1:ℝ) := by
        linarith [mul_lt_mul_of_pos_left xr hq',mul_le_mul_of_nonneg_left yl hp'.le]
      exact_mod_cast z
    have fi : (q*j-d*16384)/p ≤ i :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).2 (show _ < (i+1)*p by have hm : 0 < (i+1)*p := Nat.mul_pos (Nat.succ_pos i) hp; omega))
    have la : i ≤ (q*(j+1)-d*16384)/p := (Nat.le_div_iff_mul_le hp).2 (by omega)
    rw [bound, ite_eq_right (by omega : ¬ q*(j+1) < d*16384)]
    exact Nat.cast_le.mpr (le_hi a fi (by omega))

theorem checked {a : Array ℕ} (ok : check a = true) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    V a x ≤ (10:ℝ)^14 ∧
    1 + (bound a 64 76 3 (ix x):ℝ) * (388611009/10^9) +
        (bound a 1444 1536 69 (ix x):ℝ) * (711980135/10^9) ≤ V a x := by
  have h : ix x ≤ 16384 := Nat.floor_le_of_le (by push_cast; linarith [hx.2])
  have ch := List.all_eq_true.mp ok (ix x) (List.mem_range.mpr (Nat.lt_succ_of_le h))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ch
  rw [V,ite_eq_left hx]
  have bound' : (10:ℝ)^9 + 388611009*↑(bound a 64 76 3 (ix x)) +
      711980135*↑(bound a 1444 1536 69 (ix x)) ≤ 10^9 * ↑(a.getD (ix x) 0) := by
    exact_mod_cast ch.2
  exact ⟨by exact_mod_cast ch.1, by linarith⟩

theorem weight_sq (r : ℝ) (hr : 0 < r) : (r^((11:ℝ)/2))^2 = r^11 := by
  rw [← Real.rpow_mul_natCast hr.le]; norm_num

theorem sub {a : Array ℕ} (ok : check a = true) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 + ∑ d, V a (P.rev d x) * (P.r d)^((11:ℝ)/2) ≤ V a x := by
  have ra : (P.r false)^((11:ℝ)/2) ≤ 388611009/10^9 := by
    have e := weight_sq _ (P.pos false)
    norm_num [P] at e ⊢
    nlinarith
  have rb : (P.r true)^((11:ℝ)/2) ≤ 711980135/10^9 := by
    have e := weight_sq _ (P.pos true)
    norm_num [P] at e ⊢
    nlinarith
  have ca : V a (P.rev false x) ≤ (bound a 64 76 3 (ix x):ℝ) := by
    have z := safe a 64 76 3 (by decide) (by decide) x hx.1
    push_cast at z
    rw [show P.rev false x = (76*x-3)/64 by norm_num [System.rev,P]; ring]
    exact z
  have cb : V a (P.rev true x) ≤ (bound a 1444 1536 69 (ix x):ℝ) := by
    have z := safe a 1444 1536 69 (by decide) (by decide) x hx.1
    push_cast at z
    rw [show P.rev true x = (1536*x-69)/1444 by norm_num [System.rev,P]; ring]
    exact z
  have va := mul_le_mul ca ra (Real.rpow_nonneg (P.pos false).le _) (by positivity)
  have vb := mul_le_mul cb rb (Real.rpow_nonneg (P.pos true).le _) (by positivity)
  rw [Fintype.sum_bool]
  linarith [(checked ok hx).2]

def values : Array ℕ := parse (include_str "data/binary.txt")

theorem certificate : check (values.push 1) = true := by native_decide

theorem binary_upper : Uniform binary (11/13) := by
  have cap (z : ℝ) : V (values.push 1) z ≤ (10:ℝ)^14 := by
    by_cases hz : z ∈ Set.Icc (0:ℝ) 1
    · exact (checked certificate hz).1
    rw [V,ite_eq_right hz]; positivity
  have h := P.weighted (by norm_num [P]) (by norm_num : (0:ℝ)<11/2)
    (by norm_num : (0:ℝ)<10^14) _ (pos (values.push 1)) cap (sub certificate)
  have f : P.f = binary := by
    funext d z; cases d <;> norm_num [System.f,P,binary] <;> ring
  rw [f,show (11:ℝ)/2/(1+11/2) = 11/13 by norm_num] at h
  exact h

end BinaryUpper

/- At and outside the two fixed endpoints one DFA handles every gap, for initial probability zero. -/

namespace Ends

def Exact (x : ℝ) := ∃ (S : Type) (_ : Fintype S) (M : Machine Bool S),
    ∀ w, M.yes (w.foldl M.step M.start) ↔ x < run binary 0 w

theorem finite_tail (x : ℝ) (N : ℕ)
    (step : ∀ (w : List Bool) (d : Bool), N < w.length →
      (x < run binary 0 (w++[d]) ↔ (x < run binary 0 w ∨ d = true))) :
    Exact x := by
  classical
  let T := (Finset.range (N+1)).biUnion (words Bool)
  let bit := fun w => decide (x < run binary 0 w)
  let pack := fun w : List Bool =>
    if hm : w.length ≤ N then
      (Sum.inl (⟨w,Finset.mem_biUnion.mpr ⟨w.length,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hm),mem_words w⟩⟩ : T) : T ⊕ Bool)
    else Sum.inr (bit w)
  let upd : T ⊕ Bool → Bool → T ⊕ Bool :=
    fun s d => Sum.elim (fun q => pack (q.val++[d])) (fun b => Sum.inr (b || d)) s
  let accept : T ⊕ Bool → Prop :=
    Sum.elim (fun q => x < run binary 0 q.val) (fun b => b = true)
  have eq (w : List Bool) : w.foldl upd (pack []) = pack w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w d ih =>
      rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
      by_cases len : w.length ≤ N
      · rw [show pack w = _ from dite_eq_left len]; rfl
      · have hl : ¬(w++[d]).length ≤ N := by simp; omega
        simp only [pack,dite_eq_right len,dite_eq_right hl,upd,Sum.elim_inr,Sum.inr.injEq]
        apply Bool.eq_iff_iff.mpr
        simp [-join,bit,step w d (by omega)]
  refine ⟨T ⊕ Bool,inferInstance,⟨pack [],upd,accept⟩,?_⟩
  intro w
  change accept (w.foldl upd (pack [])) ↔ _
  rw [eq]
  unfold pack
  split <;> simp [accept,bit]

theorem band (w : List Bool) : 1/4-(361/384:ℝ)^w.length ≤ run binary 0 w ∧
    run binary 0 w ≤ 3/4 := by
  induction w using List.reverseRecOn with
  | nil => norm_num [run]
  | append_singleton w d ih =>
    rw [join,List.length_append,List.length_singleton,pow_succ]
    change _ ≤ binary d (run binary 0 w) ∧ binary d (run binary 0 w) ≤ _
    have h : 0 ≤ (361/384:ℝ)^w.length := by positivity
    cases d <;> norm_num [binary] <;> constructor <;> linarith [ih.1,ih.2]

theorem left (x : ℝ) (hx : x ≤ 1/4) : Exact x := by
  have e : ∃ ε : ℝ, 0 < ε ∧ ε < 1/40 ∧ (x = 1/4 ∨ ε < 1/4-x) := by
    rcases hx.eq_or_lt with he|hl
    · exact ⟨1/80,by norm_num,by norm_num,.inl he⟩
    · refine ⟨min (1/80) ((1/4-x)/2),lt_min (by norm_num) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num),.inr ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨ε,he,hs,hcase⟩ := e
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he (by norm_num : (361:ℝ)/384 < 1)
  apply finite_tail x N
  intro w d hn
  have hp := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 361/384)
    (by norm_num) hn.le).trans_lt hN
  have h := (band w).1
  rw [join]
  change (x < binary d (run binary 0 w)) ↔ _
  cases d
  · norm_num [binary]
    rcases hcase with eq|lt <;> constructor <;> intro z <;> linarith
  · norm_num [binary]; linarith

theorem right (x : ℝ) (hx : 3/4 ≤ x) : Exact x := by
  refine ⟨Unit,inferInstance,⟨(),fun _ _ => (),fun _ => False⟩,?_⟩
  intro w
  exact iff_of_false id (not_lt.mpr ((band w).2.trans hx))

theorem endpoints (x : ℝ) (hx : x ≤ 1/4 ∨ 3/4 ≤ x) :
    ∃ (S : Type) (_ : Fintype S) (M : Machine Bool S), ∀ y > (0:ℝ), Separates M binary 0 x y := by
  obtain ⟨S,inst,M,hm⟩ := hx.elim (left x) (right x)
  refine ⟨S,inst,M,?_⟩
  intro y hy w
  rw [hm]
  exact ⟨fun h => not_lt.mpr h,fun h => by linarith⟩
end Ends

namespace Density
open BinaryUpper

theorem same : P.f = binary := by
  funext d z; cases d <;> norm_num [System.f,P,binary] <;> ring

theorem diff (w : List Bool) (x y : ℝ) :
    run binary x w - run binary y w = P.sl w * (x-y) := by
  rw [← same,P.affine]

theorem shift {b u x : ℝ} (low : Lower binary u x b) (w : List Bool) :
    Lower binary u (run binary x w) b := by
  obtain ⟨C,hC,ε,hε,proof⟩ := low
  have hp := P.sl_pos w
  refine ⟨C*(P.sl w)^b,by positivity,ε*P.sl w,by positivity,?_⟩
  intro y hy hyε S inst M hm
  let N : Machine Bool S := ⟨M.start,M.step,fun q => M.yes (w.foldl M.step q)⟩
  have ok : Separates N binary u x (y/P.sl w) := by
    intro v
    have h := hm (v++w)
    rw [join,List.foldl_append] at h
    have d := diff w (run binary u v) x
    constructor
    · intro a; apply h.1
      linarith [mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr a)]
    · intro a; apply h.2
      linarith [(div_le_iff₀ hp).mp (show y/P.sl w ≤ run binary u v - x by linarith)]
  rw [mul_assoc, ← Real.mul_rpow hp.le (by positivity),
    show P.sl w * (1/y) = 1/(y/P.sl w) by field_simp]
  exact proof _ (by positivity) ((div_le_iff₀ hp).mpr hyε) S N ok

theorem approx (n : ℕ) (x : ℝ) (l : 1/4 ≤ x) (r : x ≤ 3/4) :
    ∃ w, |run binary star w - x| ≤ (361/384:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    refine ⟨[],?_⟩
    change |star-x| ≤ _
    unfold star
    rw [abs_le,pow_zero]
    constructor <;> linarith
  | succ n ih =>
    have cover : ∃ (d : Bool) (z : ℝ), 1/4 ≤ z ∧ z ≤ 3/4 ∧ binary d z = x := by
      by_cases left : x ≤ 1/2
      · refine ⟨false,(19*x-3/4)/16,?_⟩
        norm_num [binary]; constructor
        · linarith
        constructor <;> linarith
      · refine ⟨true,(384*x-69/4)/361,?_⟩
        norm_num [binary]; constructor
        · linarith
        constructor <;> linarith
    obtain ⟨d,z,hl,hr,rfl⟩ := cover
    obtain ⟨w,hw⟩ := ih z hl hr
    refine ⟨w++[d],?_⟩
    rw [join]
    change |binary d (run binary star w) - binary d z| ≤ _
    rw [abs_le,pow_succ]
    obtain ⟨a,b⟩ := abs_le.mp hw
    cases d <;> norm_num [binary] <;> constructor <;> linarith

theorem dense (l r : ℝ) (hl : 1/4 ≤ l) (hr : r ≤ 3/4) (hlt : l < r) :
    ∃ w, l < run binary star w ∧ run binary star w < r := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by linarith : (0:ℝ)<(r-l)/2)
    (by norm_num : (361:ℝ)/384 < 1)
  obtain ⟨w,hw⟩ := approx n ((l+r)/2) (by linarith) (by linarith)
  exact ⟨w,by constructor <;> linarith [(abs_lt.mp (hw.trans_lt hn)).1,
    (abs_lt.mp (hw.trans_lt hn)).2]⟩

theorem neighborhoods {b e u : ℝ} (point : Lower binary u star b)
    (band : ∀ a : ℝ, 453/1444 < a → a < 87/256 → Lower binary u a e)
    (l r : ℝ) (hl : 1/4 ≤ l) (hr : r ≤ 3/4) (hlt : l < r) :
    ∃ x ∈ Set.Ioo l r, Lower binary u x b ∧
      ∃ δ > (0:ℝ), ∀ z, |z-x| < δ → Lower binary u z e := by
  obtain ⟨w,a,c⟩ := dense l r hl hr hlt
  have hp := P.sl_pos w
  refine ⟨_,⟨a,c⟩,shift point w,P.sl w/100,by positivity,?_⟩
  intro z hz
  let t := star+(z-run binary star w)/P.sl w
  have h : |(z-run binary star w)/P.sl w| < 1/100 := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    linarith
  have hh : |t-star| < 1/100 := by simpa [t] using h
  have lo' := (abs_lt.mp hh).1
  have hi' := (abs_lt.mp hh).2
  unfold star at lo' hi'
  have m := shift (band t (by linarith) (by linarith)) w
  have eq : run binary t w = z := by
    have j := diff w t star
    rw [show t-star = (z-run binary star w)/P.sl w by unfold t;ring,
      mul_div_cancel₀ _ hp.ne'] at j
    linarith
  rwa [eq] at m
end Density

/- Main statements for a fixed threshold, in the original probability coordinate. -/

theorem binary_bounds (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Lower binary u star (Real.log (1899/100) / Real.log 81) ∧
    Upper binary u star (11/13) :=
  ⟨Eleven.binary_lower u,BinaryUpper.binary_upper.atPoint hu star⟩

theorem block_bounds (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Lower Eleven.macroF u star (Real.log (1899/100) / Real.log 81) ∧
    Upper Eleven.macroF u star (Real.log 19 / Real.log 81) :=
  ⟨Eleven.block_lower u,Eleven.eleven_upper.atPoint hu star⟩

theorem three_theta (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Lower Three.macroF u star (Real.log 2 / Real.log 3) ∧
    Upper Three.macroF u star (Real.log 2 / Real.log 3) :=
  ⟨(Three.three_lower u).2,Three.three_upper.atPoint hu star⟩

theorem strict_gain :
    Real.log 2 / Real.log 3 < 2/3 ∧ (2:ℝ)/3 < Real.log (1899/100) / Real.log 81 := by
  have e := Real.log_lt_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3<3^2)
  have f := Real.log_lt_log (by norm_num : (0:ℝ)<81^2)
    (by norm_num : (81:ℝ)^2<(1899/100:ℝ)^3)
  rw [Real.log_pow,Real.log_pow] at e f
  norm_num at e f
  rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num),
      div_lt_div_iff₀ (by norm_num) (Real.log_pos (by norm_num))]
  constructor <;> linarith

theorem dense_bounds (u l r : ℝ) (hl : 1/4 ≤ l) (hr : r ≤ 3/4) (hlt : l < r) :
    ∃ x ∈ Set.Ioo l r, Lower binary u x (Real.log (1899/100)/Real.log 81) ∧
      ∃ δ > (0:ℝ), ∀ z, |z-x| < δ → Lower binary u z Three.e :=
  Density.neighborhoods (Eleven.binary_lower u) (fun z a b => (Three.open_interval u z a b).1)
    l r hl hr hlt

end Separation

/-! Reproducibility checks. -/
namespace ThresholdChecks
theorem pureControl (p : Prop) (hp : p) : p := hp
theorem extControl (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem choiceControl {α : Type} (h : Nonempty α) : Nonempty α := ⟨Classical.choice h⟩
theorem funControl {α : Type} (f g : α → α) (h : ∀ x, f x = g x) : f = g := funext h
end ThresholdChecks

#print axioms ThresholdChecks.pureControl
#print axioms ThresholdChecks.extControl
#print axioms ThresholdChecks.choiceControl
#print axioms ThresholdChecks.funControl
#check Separation.three_theta
#check Separation.block_bounds
#check Separation.binary_bounds
#check Separation.System.pressure
#check Separation.BinaryUpper.binary_upper
#print axioms Separation.Three.three_lower
#print axioms Separation.Three.open_interval
#print axioms Separation.Eleven.certificate
#print axioms Separation.Eleven.block_lower
#print axioms Separation.Eleven.binary_lower
#print axioms Separation.System.finite_depth
#print axioms Separation.System.pressure
#print axioms Separation.Three.three_upper
#print axioms Separation.Eleven.eleven_upper
#print axioms Separation.BinaryUpper.binary_upper
#print axioms Separation.Ends.endpoints
#print axioms Separation.Density.neighborhoods
#print axioms Separation.binary_bounds
#print axioms Separation.block_bounds
#print axioms Separation.three_theta
#print axioms Separation.strict_gain
#print axioms Separation.dense_bounds
#print axioms Separation.Three.gridCheck
#print axioms Separation.BinaryUpper.certificate
#print axioms Separation.System.quantize
#print axioms Separation.System.lattice
