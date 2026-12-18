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

/- State complexity of uniform approximation on the same two-letter table.
   Row zero starts at probability zero, row one starts at probability one. -/
namespace Accuracy

variable {A Q : Type}

noncomputable def run (F : A → ℝ → ℝ) (u : ℝ) (w : List A) : ℝ :=
  w.foldl (fun z a => F a z) u

@[simp] theorem join (F : A → ℝ → ℝ) (u : ℝ) (w v : List A) :
    run F u (w ++ v) = run F (run F u w) v := List.foldl_append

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

end Digits
noncomputable def binary (d : Bool) (x : ℝ) : ℝ :=
  if d then (361*x + 69/4)/384 else (16*x+3/4)/19

noncomputable def star : ℝ := 30165/92416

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

end Three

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

end System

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

end BinaryUpper
open BinaryUpper
theorem same : P.f = binary := by
  funext d z; cases d <;> norm_num [System.f,P,binary] <;> ring

structure Machine (Q : Type) where
  start : Q
  step : Q → Bool → Q

def go (M : Machine Q) (w : List Bool) := w.foldl M.step M.start

def Scalar (u ε : ℝ) (M : Machine Q) (read : Q → ℝ) :=
  ∃ e : ℝ, e < ε ∧ ∀ w, |run binary u w - read (go M w)| ≤ e

noncomputable def initial (i : Bool) : ℝ := if i then 1 else 0

def Matrix (ε : ℝ) (M : Machine Q) (read : Q → Bool → Bool → ℝ) :=
  ∃ e : ℝ, e < ε ∧ ∀ w i,
    |run binary (initial i) w - read (go M w) i true| +
    |1-run binary (initial i) w - read (go M w) i false| ≤ e

theorem card_words (n : ℕ) : (words (Fin 3) n).card = 3^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,Finset.card_image_of_injOn,Finset.card_product,ih,pow_succ']
    · simp
    · intro a _ b _ eq
      have eq' := congrArg List.reverse eq
      simp at eq'
      exact Prod.ext eq'.1 eq'.2

noncomputable def suffix (w : List (Fin 3)) := w.flatMap Three.blk

theorem blocks (u : ℝ) (w : List (Fin 3)) :
    (3:ℝ)^w.length * (run binary u (suffix w) - Three.c) =
      2^w.length * (u-Three.c) + Three.h * Three.B.code w := by
  have act (z : ℝ) (v : List (Fin 3)) : run binary (Three.c+Three.h*z) (suffix v) =
      Three.c+Three.h*run Three.B.f z v := by
    induction v generalizing z with
    | nil => rfl
    | cons d v ih =>
      unfold suffix
      rw [List.flatMap_cons,join,Three.matchF]
      exact ih _
  let z := (u-Three.c)/Three.h
  have eq : u = Three.c+Three.h*z := by unfold z Three.c Three.h; ring
  rw [eq,act]
  have fw := Three.B.forward z w
  change (3:ℝ)^w.length * _ = (2:ℝ)^w.length * z + _ at fw
  linear_combination Three.h * fw

theorem code_gap {n : ℕ} (u : ℝ) (w v : words (Fin 3) n) (hne : w ≠ v) :
    Three.h ≤ (3:ℝ)^n * |run binary u (suffix w) - run binary u (suffix v)| := by
  have f := blocks u w.val
  have g := blocks u v.val
  rw [size_word w.property] at f
  rw [size_word v.property] at g
  have hneq : Three.B.code w.val ≠ Three.B.code v.val := fun he =>
    hne (Subtype.ext (Three.B.inj ((size_word w.property).trans (size_word v.property).symm) he))
  have hp : 0 < Three.h := by norm_num [Three.h]
  have a := le_abs_self (run binary u (suffix w) - run binary u (suffix v))
  have b := neg_le_abs (run binary u (suffix w) - run binary u (suffix v))
  rcases lt_or_gt_of_ne hneq with lt|gt
  · have c : (Three.B.code w.val:ℝ)+1 ≤ Three.B.code v.val := by exact_mod_cast lt
    linarith [mul_le_mul_of_nonneg_left c hp.le,
      mul_le_mul_of_nonneg_left b (show 0 ≤ (3:ℝ)^n by positivity)]
  · have c : (Three.B.code v.val:ℝ)+1 ≤ Three.B.code w.val := by exact_mod_cast gt
    linarith [mul_le_mul_of_nonneg_left c hp.le,
      mul_le_mul_of_nonneg_left a (show 0 ≤ (3:ℝ)^n by positivity)]

theorem scalar_lower {u ε : ℝ} (n : ℕ) (hε : 2*ε*3^n ≤ Three.h)
    [Fintype Q] {M : Machine Q} {read : Q → ℝ} (good : Scalar u ε M read) :
    3^n ≤ Fintype.card Q := by
  obtain ⟨e,he,h⟩ := good
  let act := fun w : words (Fin 3) n => go M (suffix w)
  have inj : Function.Injective act := by
    intro i j eq
    by_contra ne
    have l := code_gap u i j ne
    have a := h (suffix i)
    unfold act at eq
    rw [eq] at a
    have b := h (suffix j)
    rw [abs_le] at a b
    have c : |run binary u (suffix i) - run binary u (suffix j)| < 2*ε := by
      rw [abs_lt]; constructor <;> linarith
    linarith [mul_lt_mul_of_pos_left c (show (0:ℝ)<3^n by positivity)]
  simpa [card_words] using Fintype.card_le_of_injective act inj

abbrev Layer (m : ℕ) := Fin (m+1) × Fin (m+1)
def pre {m : ℕ} (ij : Layer m) :=
  List.replicate ij.1.val false ++ (List.replicate ij.2.val [true,false,false]).flatten

theorem sl_append (v w : List Bool) : P.sl (v++w) = P.sl v * P.sl w := by
  induction v with
  | nil => simp [System.sl]
  | cons d v ih => rw [List.cons_append,System.sl,ih,System.sl,mul_assoc]

theorem rate {m : ℕ} (a : Layer m) : P.sl (pre a) =
    (16/19:ℝ)^a.1.val * (2/3:ℝ)^a.2.val := by
  have pow1 (n : ℕ) : P.sl (List.replicate n false) = (16/19:ℝ)^n := by
    induction n with
    | zero => simp [System.sl]
    | succ n ih => rw [List.replicate_succ,System.sl,ih,pow_succ']; norm_num [P]
  have pow2 (n : ℕ) : P.sl (List.replicate n [true,false,false]).flatten = (2/3:ℝ)^n := by
    induction n with
    | zero => simp [System.sl]
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,sl_append,ih,pow_succ']
      norm_num [System.sl,P]
  rw [pre,sl_append,pow1,pow2]

/- A prefix uses A and the block BAA. Their denominators need only 57^m. -/
def coeff {m : ℕ} (a : Layer m) := 16^a.1.val * 19^(m-a.1.val) * 2^a.2.val
def num {m : ℕ} (a : Layer m) := coeff a * 3^(m-a.2.val)

theorem scaled {m : ℕ} (a : Layer m) :
    (57:ℝ)^m * P.sl (pre a) = num a := by
  rw [rate,div_pow,div_pow,show (57:ℝ) = 19*3 by norm_num,mul_pow]
  unfold num coeff
  push_cast
  have h (z : ℝ) (i : Fin (m+1)) : z^m = z^i.val * z^(m-i.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  rw [h 19 a.1,h 3 a.2]
  field_simp

theorem neq_num {m : ℕ} (a b : Layer m) (lt : a.2.val < b.2.val) : num a ≠ num b := by
  have cop : Nat.Coprime 3 (coeff b) :=
    ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 16)).mul_right
      (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 19))).mul_right
        (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2))
  intro e
  unfold num at e
  rw [show m-a.2.val = (b.2.val-a.2.val)+(m-b.2.val) by omega, pow_add,← mul_assoc] at e
  have c := Nat.eq_of_mul_eq_mul_right (show 0 < 3^(m-b.2.val) by positivity) e
  have dv : 3 ∣ coeff b := c ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : b.2.val-a.2.val ≠ 0)) (coeff a)
  have h : 3 ∣ 1 := cop.gcd_eq_one ▸ (Nat.dvd_gcd (dvd_refl 3) dv)
  omega

theorem unique {m : ℕ} : Function.Injective (@num m) := by
  intro a b e
  have j : a.2.val = b.2.val := by
    rcases lt_trichotomy a.2.val b.2.val with lt | eq | gt
    · exact (neq_num a b lt e).elim
    · exact eq
    · exact (neq_num b a gt e.symm).elim
  have h : P.sl (pre a) = P.sl (pre b) :=
    mul_left_cancel₀ (show (57:ℝ)^m ≠ 0 by positivity) (by rw [scaled,scaled,e])
  rw [rate,rate,j] at h
  have r := mul_right_cancel₀ (show (2/3:ℝ)^b.2.val ≠ 0 by positivity) h
  have i := (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<16/19) (by norm_num)).injective r
  exact Prod.ext (Fin.ext i) (Fin.ext j)

theorem slope_gap {m : ℕ} (a b : Layer m) (ne : a ≠ b) :
    1 ≤ (57:ℝ)^m * |P.sl (pre a)-P.sl (pre b)| := by
  rw [← abs_of_pos (show 0 < (57:ℝ)^m by positivity), ← abs_mul,mul_sub,scaled,scaled]
  rcases lt_or_gt_of_ne (unique.ne ne) with lt|gt
  · have l : (num a:ℝ)+1 ≤ num b := by exact_mod_cast lt
    linarith [neg_le_abs ((num a:ℝ)-num b)]
  · have l : (num b:ℝ)+1 ≤ num a := by exact_mod_cast gt
    linarith [le_abs_self ((num a:ℝ)-num b)]

theorem rows (v : List Bool) {n : ℕ} (w : words (Fin 3) n) :
    3^n * (run binary 1 (v++suffix w) - run binary 0 (v++suffix w)) = 2^n * P.sl v := by
  have a := blocks (run binary 1 v) w.val
  have b := blocks (run binary 0 v) w.val
  rw [size_word w.property] at a b
  have h := P.affine v 1 0
  rw [same] at h
  rw [join,join]
  linear_combination a - b + (2:ℝ)^n * h

theorem matrix_lower {ε : ℝ} (n m : ℕ) (len : 6*m ≤ n)
    (hε : 4*ε*3^n ≤ Three.h)
    [Fintype Q] {M : Machine Q} {read : Q → Bool → Bool → ℝ} (good : Matrix ε M read) :
    (m+1)^2 * 3^n ≤ Fintype.card Q := by
  obtain ⟨e,he,h⟩ := good
  have err (w : List Bool) (d : Bool) :
      |run binary (initial d) w - read (go M w) d true| ≤ e :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (h w d)
  have close (u v : List Bool) (eq : go M u = go M v) (d : Bool) :
      |run binary (initial d) u - run binary (initial d) v| < 2*ε := by
    have a := abs_le.mp (err u d)
    have b := abs_le.mp (err v d)
    rw [eq] at a
    rw [abs_lt]; constructor <;> linarith
  let act := fun p : Layer m × ↥(words (Fin 3) n) => go M (pre p.1 ++ suffix p.2)
  have inj : Function.Injective act := by
    rintro ⟨a,w⟩ ⟨b,v⟩ eq
    have a0 := close (pre a ++ suffix w) (pre b ++ suffix v) eq false
    have a1 := close (pre a ++ suffix w) (pre b ++ suffix v) eq true
    simp only [initial,Bool.false_eq_true,↓reduceIte] at a0 a1
    have hn : 0 < (3:ℝ)^n := by positivity
    have ab : a = b := by
      by_contra ne
      have h57 : (57:ℝ)^m ≤ 2^n := by
        apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) len)
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have sep := (slope_gap a b ne).trans (mul_le_mul_of_nonneg_right h57 (abs_nonneg _))
      rw [← abs_of_pos (show 0 < (2:ℝ)^n by positivity),← abs_mul,mul_sub,
        ← rows (pre a) w,← rows (pre b) v] at sep
      have ht : Three.h ≤ 1 := by norm_num [Three.h]
      have u := abs_lt.mp a0
      have z := abs_lt.mp a1
      have bound : |3^n * (run binary 1 (pre a++suffix w) - run binary 0 (pre a++suffix w)) -
          3^n * (run binary 1 (pre b++suffix v) - run binary 0 (pre b++suffix v))| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [mul_lt_mul_of_pos_left u.1 hn, mul_lt_mul_of_pos_left u.2 hn,
          mul_lt_mul_of_pos_left z.1 hn,mul_lt_mul_of_pos_left z.2 hn]
      exact bound.not_ge sep
    subst b
    have sameW : w = v := by
      by_contra ne
      rw [join,join] at a0
      have z := code_gap (run binary 0 (pre a)) w v ne
      have hn' := mul_lt_mul_of_pos_left a0 hn
      linarith [show 0 < Three.h by norm_num [Three.h]]
    rw [sameW]
  simpa [Layer,card_words,sq] using Fintype.card_le_of_injective act inj

theorem scalar_machine (u ε : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε)
    (hs : ε ≤ 1) :
    ∃ (S : Type) (_ : Fintype S) (M : Machine S) (read : S → ℝ),
      (∀ w, |run binary u w - read (go M w)| ≤ ε/8) ∧
      (Fintype.card S:ℝ) ≤ 161/ε := by
  obtain ⟨T,card,inside,R,round⟩ := System.grid ∅
    (show (0:ℝ)<ε/160 by positivity)
  let M : Machine T := ⟨R u,fun s d => R (P.f d s.val)⟩
  refine ⟨T,inferInstance,M,Subtype.val,?_,?_⟩
  · intro w
    rw [← same]
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨l,r,_⟩ := round u hu
      change |u-(R u).val| ≤ ε/8
      rw [abs_le]; constructor <;> linarith
    | append_singleton w d ih =>
      rw [join,go,List.foldl_append]
      let z := (go M w).val
      change |P.f d (run P.f u w) - (R (P.f d z)).val| ≤ ε/8
      obtain ⟨l,r,_⟩ := round _ (P.preserves d (inside (go M w)))
      have q : P.r d ≤ 19/20 := by cases d <;> norm_num [P]
      have p := P.pos d
      have z0 : P.f d (run P.f u w) - P.f d z = P.r d * (run P.f u w-z) := by
        unfold System.f; ring
      have k : |P.f d (run P.f u w) - P.f d z| ≤ 19/20*(ε/8) := by
        rw [z0,abs_mul,abs_of_pos p]
        exact mul_le_mul q ih (abs_nonneg _) (by norm_num)
      change (R (P.f d z)).val ≤ P.f d z at l
      change P.f d z ≤ (R (P.f d z)).val + ε/160 at r
      rw [abs_le] at k ⊢
      constructor <;> linarith
  · rw [Fintype.card_coe]
    apply le_trans card
    simp only [Finset.card_empty,Nat.cast_zero,zero_add]
    field_simp
    linarith

theorem counts (w : List Bool) : ∃ i j : ℕ, i+j=w.length ∧
    P.sl w = (16/19:ℝ)^i * (361/384:ℝ)^j := by
  induction w with
  | nil => exact ⟨0,0,rfl,by norm_num [System.sl]⟩
  | cons d w ih =>
    obtain ⟨i,j,a,b⟩ := ih
    cases d
    · refine ⟨i+1,j, by simp; omega,?_⟩
      rw [System.sl,b,pow_succ]; norm_num [P]; ring
    · refine ⟨i,j+1, by simp; omega,?_⟩
      rw [System.sl,b,pow_succ]; norm_num [P]; ring

theorem slope_bound (w : List Bool) : P.sl w ≤ (361/384:ℝ)^w.length := by
  induction w with
  | nil => simp [System.sl]
  | cons d w ih =>
    rw [System.sl,List.length_cons,pow_succ']
    exact mul_le_mul (P.bd d) ih (P.sl_pos w).le (by norm_num [P])

theorem slope_machine (N : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (M : Machine S) (read : S → ℝ),
      (∀ w, |P.sl w - read (go M w)| ≤ (361/384:ℝ)^N) ∧
      Fintype.card S ≤ N^2+1 := by
  classical
  let s := (Finset.range N ×ˢ Finset.range N).image
    (fun p => (16/19:ℝ)^p.1 * (361/384:ℝ)^p.2)
  let T := insert (0:ℝ) s
  let project := fun r : ℝ => if h : r ∈ T then (⟨r,h⟩:T) else ⟨0,Finset.mem_insert_self _ _⟩
  have hit (r : ℝ) (hr : r ∈ T) : (project r).val = r := by
    simp [project,hr]
  have zero := hit 0 (Finset.mem_insert_self _ _)
  let M : Machine T := ⟨project 1, fun q d => project (P.r d*q.val)⟩
  have small (w : List Bool) (lt : w.length < N) : P.sl w ∈ T := by
    obtain ⟨i,j,len,rate'⟩ := counts w
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp;omega),
        Finset.mem_range.mpr (by dsimp;omega)⟩,rate'.symm⟩)
  have prop (w : List Bool) :
      (go M w).val = P.sl w ∨ ((go M w).val = 0 ∧ N ≤ w.length) := by
    have proj (v : List Bool) :
        (project (P.sl v)).val = P.sl v ∨ ((project (P.sl v)).val = 0 ∧ N ≤ v.length) := by
      by_cases h : P.sl v ∈ T
      · exact .inl (hit _ h)
      exact .inr ⟨by simp [project,h],le_of_not_gt (fun lt => h (small v lt))⟩
    induction w using List.reverseRecOn with
    | nil => exact proj []
    | append_singleton w d ih =>
      have e : go M (w++[d]) = project (P.r d*(go M w).val) := by
        rw [go,List.foldl_append]; rfl
      rw [e]
      rcases ih with h|⟨h,l⟩
      · rw [h,← System.sl_last]
        exact proj _
      · rw [h,mul_zero,zero]
        exact .inr ⟨rfl,by simp;omega⟩
  refine ⟨T,inferInstance,M,Subtype.val,?_,?_⟩
  · intro w
    rcases prop w with h|⟨h,l⟩
    · rw [h,sub_self,abs_zero]; positivity
    rw [h,sub_zero,abs_of_pos (P.sl_pos _)]
    exact (slope_bound w).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) l)
  · rw [Fintype.card_coe]
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    unfold s
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_range,sq]

theorem matrix_machine (ε : ℝ) (he : 0 < ε) (hs : ε ≤ 1) (N : ℕ)
    (hN : (361/384:ℝ)^N ≤ ε/8) :
    ∃ (S : Type) (_ : Fintype S) (M : Machine S) (read : S → Bool → Bool → ℝ),
      Matrix ε M read ∧ (Fintype.card S:ℝ) ≤ 161/ε * ((N:ℝ)^2+1) := by
  obtain ⟨S,inst,M,p,err,cs⟩ := scalar_machine 0 ε (by simp) he hs
  obtain ⟨T,inst',D,r,rate',ct⟩ := slope_machine N
  let U : Machine (S × T) :=
    ⟨(M.start,D.start),fun s d => (M.step s.1 d,D.step s.2 d)⟩
  let q := fun z : S × T => fun i : Bool => p z.1 + initial i * r z.2
  let out := fun z : S × T => fun i j : Bool => if j then q z i else 1-q z i
  have prod (w : List Bool) : go U w = (go M w,go D w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w d ih =>
      unfold go at *
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
      rfl
  refine ⟨S × T,inferInstance,U,out,?_,?_⟩
  · refine ⟨ε/2,by linarith,?_⟩
    intro w i
    rw [prod]
    change |run binary (initial i) w - q (go M w,go D w) i| +
      |1-run binary (initial i) w - (1-q (go M w,go D w) i)| ≤ _
    have a := abs_le.mp (err w)
    have b := abs_le.mp ((rate' w).trans hN)
    have c := P.affine w 1 0
    rw [same] at c
    have l : |run binary (initial i) w - q (go M w,go D w) i| ≤ ε/4 := by
      cases i <;> simp only [initial,q,Bool.false_eq_true,↓reduceIte,abs_le] <;>
        constructor <;> linarith
    rw [show 1-run binary (initial i) w - (1-q (go M w,go D w) i) =
          -(run binary (initial i) w - q (go M w,go D w) i) by ring,abs_neg]
    linarith
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul cs (by exact_mod_cast ct) (by positivity) (by positivity)

noncomputable def C : ℝ := Three.h / 4
noncomputable def L (ε : ℝ) := Real.log (1/ε)
noncomputable def base : ℝ := Real.log 3
theorem bp : 0 < base := Real.log_pos (by norm_num)
theorem cp : 0 < C := by norm_num [C,Three.h]
theorem csmall : C ≤ 1 := by norm_num [C,Three.h]

theorem choose_lower (ε : ℝ) (he : 0 < ε) (hs : ε ≤ C^2) :
    ∃ n m : ℕ, 6*m ≤ n ∧ 4*ε*3^n ≤ Three.h ∧
      C/3 * (1/ε) ≤ 3^n ∧ L ε / (12*base) ≤ (m+1:ℝ) := by
  have hc := cp
  have h1 : 1 ≤ C/ε := (one_le_div he).mpr (hs.trans (by nlinarith [csmall]))
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ)<3)
  refine ⟨n,n/6,by omega,?_,?_,?_⟩
  · rw [le_div_iff₀ he] at hn
    unfold C at hn
    linarith
  · rw [div_lt_iff₀ he,pow_succ] at hn'
    field_simp
    linarith
  · have ln := Real.log_le_log (by positivity : 0 < 1/ε)
      (show 1/ε ≤ (C/ε)^2 by rw [div_pow]; field_simp; exact hs)
    rw [Real.log_pow] at ln
    have ls := Real.log_le_log (by positivity) hn'.le
    rw [Real.log_pow] at ls
    push_cast at ln ls
    have n6 : (n:ℝ)+1 ≤ 6*((↑(n/6 : ℕ):ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 6*(n/6+1) by omega)
    rw [div_le_iff₀ (mul_pos (by norm_num) bp)]
    unfold base L
    linarith [mul_le_mul_of_nonneg_right n6 (Real.log_pos (by norm_num : (1:ℝ)<3)).le]

theorem choose_upper (ε : ℝ) (he : 0 < ε) (hs : ε ≤ 1/3) :
    ∃ N : ℕ, (361/384:ℝ)^N ≤ ε/8 ∧
      (N:ℝ)^2+1 ≤ (128^2+1)*(L ε / base)^2 := by
  have h3 : 3 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((by norm_num : (1:ℝ) ≤ 3).trans h3)
    (by norm_num : (1:ℝ)<3)
  refine ⟨64*(k+1),?_,?_⟩
  · rw [pow_mul]
    have e := pow_le_pow_left₀ (by positivity : 0 ≤ (361/384:ℝ)^64)
      (by norm_num : (361/384:ℝ)^64 ≤ 1/(8*3)) (k+1)
    apply e.trans
    rw [div_pow,mul_pow,one_pow]
    have e8 : (8:ℝ) ≤ 8^(k+1) := le_self_pow₀ (by norm_num) (by omega)
    have le := mul_le_mul_of_nonneg_right e8 (by positivity : 0 ≤ (3:ℝ)^(k+1))
    rw [div_lt_iff₀ he] at hk'
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left le he.le]
  · have hb := bp
    have big : 1 ≤ L ε / base :=
      (one_le_div hb).mpr (Real.log_le_log (by norm_num) h3)
    have l : (k:ℝ) ≤ L ε / base := by
      have z := Real.log_le_log (by positivity) hk
      rw [Real.log_pow] at z
      exact (le_div_iff₀ hb).mpr z
    push_cast
    have t : 64*((k:ℝ)+1) ≤ 128*(L ε/base) := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity) t 2]

/-- One fixed starting probability. Both bounds allow arbitrary real readouts. -/
theorem scalar_theta (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    (∀ (S : Type) [Fintype S] (M : Machine S) (r : S → ℝ),
      Scalar u ε M r → c*(1/ε) ≤ (Fintype.card S : ℝ)) ∧
    (∃ (S : Type) (_ : Fintype S) (M : Machine S) (r : S → ℝ),
      Scalar u ε M r ∧ (Fintype.card S:ℝ) ≤ K*(1/ε)) := by
  have h := cp
  refine ⟨C/3,by positivity,161,by norm_num,min (C^2) 1,by positivity,?_⟩
  intro ε he hs
  obtain ⟨n,_,_,small,lower,_⟩ := choose_lower ε he (le_min_iff.mp hs).1
  constructor
  · intro S inst M r ok
    have s : 2*ε*3^n ≤ Three.h := by linarith [show 0 < ε*3^n by positivity]
    exact lower.trans (by exact_mod_cast scalar_lower n s ok)
  · obtain ⟨S,inst,M,r,ok,cs⟩ := scalar_machine u ε hu he (le_min_iff.mp hs).2
    exact ⟨S,inst,M,r,⟨ε/8,by linarith,ok⟩,by rw [← mul_div_assoc,mul_one]; exact cs⟩

/-- One machine approximates both rows, with a uniform strict margin
    in the maximum absolute row-sum norm. -/
theorem matrix_theta :
    ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    (∀ (S : Type) [Fintype S] (M : Machine S) (r : S → Bool → Bool → ℝ),
      Matrix ε M r → c*(1/ε)*Real.log (1/ε)^2 ≤ (Fintype.card S : ℝ)) ∧
    (∃ (S : Type) (_ : Fintype S) (M : Machine S) (r : S → Bool → Bool → ℝ),
      Matrix ε M r ∧ (Fintype.card S:ℝ) ≤ K*(1/ε)*Real.log (1/ε)^2) := by
  have hb := bp
  have hc := cp
  refine ⟨C/3/(12*base)^2,by positivity,161*(128^2+1)/base^2,by positivity,
    min (C^2) (1/3),by positivity,?_⟩
  intro ε he hs
  obtain ⟨h1,h2⟩ := le_min_iff.mp hs
  constructor
  · intro S inst M r ok
    obtain ⟨n,m,hm,hε,hn,hl⟩ := choose_lower ε he h1
    have bound := matrix_lower n m hm hε ok
    have big : 0 ≤ L ε := Real.log_nonneg ((one_le_div he).mpr (by linarith))
    calc
      _ = (L ε / (12*base))^2 * (C/3*(1/ε)) := by unfold L; ring
      _ ≤ (m+1:ℝ)^2 * 3^n := mul_le_mul
        (pow_le_pow_left₀ (by positivity) hl 2) hn (by positivity) (by positivity)
      _ ≤ _ := by exact_mod_cast bound
  · obtain ⟨N,s,t⟩ := choose_upper ε he h2
    obtain ⟨S,inst,M,r,m,card⟩ := matrix_machine ε he (by linarith) N s
    refine ⟨S,inst,M,r,m,card.trans ?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 161/ε))
    unfold L
    exact le_of_eq (by ring)

theorem positive_noncommuting :
    (∀ d : Bool, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < binary d x ∧ binary d x < 1) ∧
    ∀ x : ℝ, run binary x [false,true] ≠ run binary x [true,false] := by
  constructor
  · intro d x hx; cases d <;> norm_num [binary] <;> constructor <;> linarith [hx.1,hx.2]
  · intro x; norm_num [run,binary]; linarith

namespace Unary

structure Letter where
  r : ℝ
  t : ℝ
  first : 0 ≤ t
  last : t ≤ 1
  other : 0 ≤ r + t
  bound : r + t ≤ 1

variable (a : Letter)

noncomputable def Letter.val : ℕ → ℝ → ℝ
  | 0,z => z
  | n+1,z => a.r*val n z + a.t

open Letter
theorem Letter.little (z : ℝ) (h : z ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    a.val n z ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [val,Set.mem_Icc]
    rcases le_total 0 a.r with p|p <;> constructor <;>
      nlinarith [ih.1,ih.2,a.first,a.last,a.other,a.bound]

theorem Letter.sub (x y : ℝ) (n : ℕ) : a.val n x - a.val n y = a.r^n*(x-y) := by
  induction n with
  | zero => simp [val]
  | succ n ih => rw [val,val,pow_succ]; linear_combination a.r * ih

structure Counter (S : Type) where
  q : S
  step : S → S
  read : S → Bool → Bool → ℝ

def Correct {S : Type} (M : Counter S) (ε : ℝ) := ∃ e : ℝ, e < ε ∧
    ∀ (n : ℕ) (i : Bool),
    |a.val n (initial i) - M.read (M.step^[n] M.q) i true| +
    |1-a.val n (initial i) - M.read (M.step^[n] M.q) i false| ≤ e

theorem upper {N : ℕ} {ε : ℝ} (h : 2*|a.r|^N < ε) :
    ∃ M : Counter (Fin (N+1)), Correct a M ε := by
  let s := fun n => (⟨min n N, Nat.lt_succ_of_le (min_le_right n N)⟩ : Fin (N+1))
  let f := fun i : Fin (N+1) => s (i.val+1)
  have st (n : ℕ) : f^[n] (s 0) = s n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      apply Fin.ext
      change min (min n N + 1) N = min (n+1) N
      omega
  have eq (n : ℕ) (z : ℝ) : ∀ k, a.val (k+n) z = a.val k (a.val n z) := by
    intro k
    induction k with
    | zero => simp [val]
    | succ N ih =>
      rw [Nat.succ_add,val,ih,val]
  let read := fun (k : Fin (N+1)) (i j : Bool) =>
    if j then a.val k.val (initial i) else 1-a.val k.val (initial i)
  refine ⟨⟨s 0,f,read⟩,2*|a.r|^N,h,?_⟩
  intro n i
  simp only [st,read,↓reduceIte,Bool.false_eq_true]
  let z := initial i
  have e : |a.val n z - a.val (s n).val z| ≤ |a.r|^N := by
    change |a.val n z - a.val (min n N) z| ≤ _
    rcases le_total n N with le|ge
    · rw [min_eq_left le,sub_self,abs_zero]; positivity
    rw [min_eq_right ge]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [eq,a.sub,abs_mul,abs_pow]
    have hz : z ∈ Set.Icc (0:ℝ) 1 := by cases i <;> norm_num [z,initial]
    have h1 := a.little z hz m
    exact mul_le_of_le_one_right (by positivity)
      (abs_le.mpr (by constructor <;> linarith [hz.1,hz.2,h1.1,h1.2]))
  rw [show 1-a.val n (initial i) - (1-a.val (s n).val (initial i)) =
    -(a.val n z - a.val (s n).val z) by unfold z; ring,abs_neg]
  change |a.val n z - a.val (s n).val z| + _ ≤ _
  linarith

theorem lower {n : ℕ} {ε : ℝ} (hr : 0 < |a.r|) (hs : |a.r| < 1)
    (he : 4*ε ≤ (1-|a.r|)*|a.r|^n)
    {S : Type} [Fintype S] {M : Counter S} (good : Correct a M ε) :
    n+1 ≤ Fintype.card S := by
  obtain ⟨e,le,pf⟩ := good
  let q := fun k : Fin (n+1) => M.step^[k.val] M.q
  have gap (i : Fin (n+1)) :
      |a.r^i.val - (M.read (q i) true true - M.read (q i) false true)| ≤ 2*e := by
    have d := a.sub 1 0 i.val
    have u := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans (pf i.val true))
    have v := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans (pf i.val false))
    simp only [initial,Bool.false_eq_true,↓reduceIte] at u v
    unfold q
    rw [abs_le]
    constructor <;> linarith
  have dis (i j : Fin (n+1)) (lt : i < j) : q i ≠ q j := by
    intro eq
    have gi := abs_le.mp (gap i)
    rw [eq] at gi
    have gj := abs_le.mp (gap j)
    have high : |a.r^i.val-a.r^j.val| ≤ 4*e := by rw [abs_le]; constructor <;> linarith
    have diff := abs_sub_abs_le_abs_sub (a.r^i.val) (a.r^j.val)
    rw [abs_pow,abs_pow] at diff
    have t := pow_le_pow_of_le_one hr.le hs.le (show i.val+1 ≤ j.val from lt)
    have l := pow_le_pow_of_le_one hr.le hs.le (show i.val ≤ n by omega)
    rw [pow_succ] at t
    linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hs.le)]
  have inj : Function.Injective q := by
    intro i j eq
    rcases lt_trichotomy i j with lt|h|gt
    · exact (dis i j lt eq).elim
    · exact h
    · exact (dis j i gt eq.symm).elim
  simpa using Fintype.card_le_of_injective q inj

theorem logarithmic (hr : 0 < |a.r|) (hs : |a.r| < 1) :
    ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (∀ (S : Type) [Fintype S] (M : Counter S), Correct a M ε →
        c*Real.log (1/ε) ≤ (Fintype.card S:ℝ)) ∧
      (∃ (S : Type) (_ : Fintype S) (M : Counter S), Correct a M ε ∧
        (Fintype.card S:ℝ) ≤ K*Real.log (1/ε)) := by
  let g := (1-|a.r|)/4
  let b := 1/|a.r|
  have hb : 1 < b := (one_lt_div hr).mpr hs
  have hL := Real.log_pos hb
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp : 0 < g := by unfold g; linarith
  have h1 : g ≤ 1 := by unfold g; linarith
  refine ⟨1/(2*Real.log b),by positivity,2/Real.log b+2/Real.log 2,by positivity,
    min (g^2) (1/2),by positivity,?_⟩
  intro ε he ht
  obtain ⟨small,tiny⟩ := le_min_iff.mp ht
  constructor
  · intro S inst M good
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
      ((one_le_div he).mpr (small.trans (show g^2 ≤ g by nlinarith))) hb
    have e : 4*ε ≤ (1-|a.r|)*|a.r|^n := by
      unfold b g at hn
      rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) he] at hn
      linarith
    have card : (n:ℝ)+1 ≤ Fintype.card S := by exact_mod_cast lower a hr hs e good
    apply le_trans _ card
    have l := Real.log_le_log (by positivity : 0 < 1/ε)
      (show 1/ε ≤ (g/ε)^2 by rw [div_pow]; field_simp; exact small)
    have z := Real.log_le_log (by positivity) hn'.le
    rw [Real.log_pow] at l z
    push_cast at l z
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
      ((one_le_div he).mpr (by linarith : ε ≤ 2)) hb
    have hl : 2*|a.r|^(n+1) < ε := by
      unfold b at hn'
      rw [div_pow,one_pow,div_lt_div_iff₀ he (by positivity)] at hn'
      linarith
    obtain ⟨M,hm⟩ := upper a hl
    refine ⟨Fin (n+1+1),inferInstance,M,hm,?_⟩
    rw [Fintype.card_fin]
    push_cast
    have z := Real.log_le_log (by positivity) hn
    rw [Real.log_pow,show 2/ε = 2*(1/ε) by ring,
      Real.log_mul (by norm_num) (by positivity)] at z
    have l := Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr
      (show 2*ε ≤ 1 by linarith))
    have h : (n:ℝ) ≤ 2/Real.log b * Real.log (1/ε) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hL]; linarith
    have e : (2:ℝ) ≤ 2/Real.log 2 * Real.log (1/ε) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ h2]; linarith
    linarith

theorem finite_cases (h : ¬(0 < |a.r| ∧ |a.r| < 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ (S : Type) (_ : Fintype S) (M : Counter S), Correct a M ε ∧ Fintype.card S ≤ 2 := by
  by_cases hz : |a.r| = 0
  · obtain ⟨M,hm⟩ := upper a (N:=1) (show 2*|a.r|^1 < ε by simp [hz,he])
    exact ⟨Fin 2,inferInstance,M,hm,by simp⟩
  have eq : |a.r| = 1 := by
    have l := a.first
    have r := a.last
    have k := a.other
    have u := a.bound
    exact le_antisymm (abs_le.mpr ⟨by linarith,by linarith⟩)
      (le_of_not_gt (fun x => h ⟨lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz),x⟩))
  let step := fun s : Bool => if a.r = 1 then s else !s
  let q := fun (s i : Bool) => if s then 1-initial i else initial i
  let read := fun s i (j : Bool) => if j then q s i else 1-q s i
  have act (n : ℕ) (i : Bool) : a.val n (initial i) = q (step^[n] false) i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [val,ih,Function.iterate_succ_apply']
      have casesR : a.r = 1 ∨ a.r = -1 := by
        rcases le_total 0 a.r with p|p
        · rw [abs_of_nonneg p] at eq; exact .inl eq
        rw [abs_of_nonpos p] at eq
        exact .inr (by linarith)
      generalize step^[n] false = s
      cases s <;> rcases casesR with h|h <;> norm_num [q,step,h] <;>
        linarith [a.first,a.last,a.other,a.bound]
  refine ⟨Bool,inferInstance,⟨false,step,read⟩,⟨0,he,?_⟩,by simp⟩
  intro n i
  simp [read,act]

end Unary
end Accuracy

/-! Reproducibility checks. -/
namespace BinaryAccuracyChecks
theorem pureControl (p : Prop) (hp : p) : p := hp
theorem extControl (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem choiceControl {α : Type} (h : Nonempty α) : Nonempty α := ⟨Classical.choice h⟩
theorem funControl {α : Type} (f g : α → α) (h : ∀ x, f x = g x) : f = g := funext h
end BinaryAccuracyChecks

#print axioms BinaryAccuracyChecks.pureControl
#print axioms BinaryAccuracyChecks.extControl
#print axioms BinaryAccuracyChecks.choiceControl
#print axioms BinaryAccuracyChecks.funControl
#check Accuracy.matrix_theta
#check Accuracy.scalar_theta
#check Accuracy.Unary.logarithmic
#print axioms Accuracy.scalar_lower
#print axioms Accuracy.matrix_lower
#print axioms Accuracy.matrix_theta
#print axioms Accuracy.scalar_theta
#print axioms Accuracy.positive_noncommuting
#print axioms Accuracy.Unary.logarithmic
#print axioms Accuracy.Unary.finite_cases
