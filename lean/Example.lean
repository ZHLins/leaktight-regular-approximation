import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card

namespace LT.Example
abbrev Q := Fin 2
abbrev S := Fin 11
/-- Column zero, with all output and enclosure entries scaled by 64. -/
def data : S → Q → ℚ :=
  ![![64,0],![32,16],![48,32],![24,20],![40,36],![28,24],![44,40],
    ![22,21],![38,37],![26,25],![42,41]]

def step (s : S) (a : Bool) : S :=
  if a then (![2,4,6,8,10,8,10,8,10,8,10] : Fin 11 → S) s
  else (![1,3,5,7,9,7,9,7,9,7,9] : Fin 11 → S) s

def accept : S → Bool := ![true,true,true,false,true,true,true,false,true,true,true]
def run (w : List Bool) := w.foldl step 0

def source (a : Bool) : Matrix Q Q ℚ :=
  if a then !![3/4,1/4;1/2,1/2] else !![1/2,1/2;1/4,3/4]
def actual (w : List Bool) : Matrix Q Q ℚ := (w.map source).prod
def output (s : S) (i j : Q) : ℚ := if j = 0 then data s i / 64 else 1 - data s i / 64
def err (s : S) : ℚ := if s.val < 7 then 0 else 3/32

def low (s : S) (i : Q) := if s.val < 7 then data s i else data s 1
def high (s : S) (i : Q) := if s.val < 7 then data s i else data s 1 + 2
def update (a : Bool) (x : ℚ) : ℚ := x/4 + if a then 32 else 16

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem cell (s : S) (i : Q) (a : Bool) :
    low (step s a) i ≤ update a (low s i) ∧ update a (high s i) ≤ high (step s a) i := by
  fin_cases s <;> fin_cases i <;> cases a <;> decide +kernel

set_option maxHeartbeats 1800000 in
theorem label (s : S) (i : Q) :
    data s i - 32 * err s ≤ low s i ∧ high s i ≤ data s i + 32 * err s ∧
    err s ≤ 3/32 ∧ (accept s = true ↔ 24 < data s 0) := by
  fin_cases s <;> fin_cases i <;> decide +kernel

theorem invariant (w : List Bool) (i : Q) :
    actual w i 1 = 1 - actual w i 0 ∧
    low (run w) i ≤ 64 * actual w i 0 ∧ 64 * actual w i 0 ≤ high (run w) i := by
  induction w using List.reverseRecOn with
  | nil => fin_cases i <;> norm_num [actual,run,Matrix.one_apply,low,high,data]
  | append_singleton w a ih =>
    have u : actual (w++[a]) = actual w * source a := by simp [actual]
    have t : run (w++[a]) = step (run w) a := by simp [run,List.foldl_append]
    have e : 64 * actual (w++[a]) i 0 = update a (64 * actual w i 0) := by
      rw [u,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
      cases a <;> norm_num [source,update,ih.1] <;> ring
    refine ⟨?_,?_⟩
    · rw [u,Matrix.mul_apply,Matrix.mul_apply]
      cases a <;> norm_num [Fin.sum_univ_succ,source,ih.1] <;> ring
    · rw [e,t]
      obtain ⟨l,r⟩ := cell (run w) i a
      unfold update at *
      constructor <;> linarith [ih.2.1,ih.2.2]

theorem errBound (w : List Bool) (i : Q) :
    (∑ j, |actual w i j - output (run w) i j|) ≤ err (run w) ∧ err (run w) < 1/8 := by
  obtain ⟨total,l,r⟩ := invariant w i
  obtain ⟨a,b,c,_⟩ := label (run w) i
  have e : actual w i 1 - output (run w) i 1 = -(actual w i 0 - output (run w) i 0) := by
    norm_num [total,output]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change |actual w i 0 - output (run w) i 0| +
    (|actual w i 1 - output (run w) i 1| + 0) ≤ _ ∧ _
  rw [e,abs_neg,add_zero]
  have q : |actual w i 0 - output (run w) i 0| ≤ err (run w) / 2 := by
    rw [abs_le]; simp only [output,↓reduceIte]; constructor <;> linarith
  constructor <;> linarith

theorem cut (w : List Bool) :
    (1/2 ≤ actual w 0 0 → accept (run w) = true) ∧
    (accept (run w) = true → 1/4 < actual w 0 0) := by
  obtain ⟨_,l,r⟩ := invariant w 0
  obtain ⟨a,b,c,e⟩ := label (run w) 0
  rw [e]
  constructor <;> intro h <;> linarith

end LT.Example

/-! Reproducibility checks. -/
namespace ExampleChecks
theorem pureControl (p : Prop) (hp : p) : p := hp
theorem extControl (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem choiceControl {α : Type} (h : Nonempty α) : Nonempty α := ⟨Classical.choice h⟩
theorem funControl {α : Type} (f g : α → α) (h : ∀ x, f x = g x) : f = g := funext h
end ExampleChecks

#print axioms ExampleChecks.pureControl
#print axioms ExampleChecks.extControl
#print axioms ExampleChecks.choiceControl
#print axioms ExampleChecks.funControl
#check LT.Example.errBound
#check LT.Example.cut
#print axioms LT.Example.cell
#print axioms LT.Example.label
#print axioms LT.Example.invariant
#print axioms LT.Example.errBound
#print axioms LT.Example.cut
