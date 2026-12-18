import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Std
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.FreeMonoid.Basic

noncomputable section
/-!
# Leaktight stochastic systems and regular approximation over the reals
Lean 4.36 with Mathlib. LT.Sem proves the semantic characterization.
LT.Inv proves the converse by comparing short and long powers.
The final equivalences quantify over the entire transition table.
-/
/-! ## Common -/

/-! Finite words and regular expressions, with extensional language semantics. -/
namespace LT

abbrev Lang (A : Type) := List A → Prop
variable {A : Type}

def cat (P Q : Lang A) : Lang A :=
  fun w => ∃ x y, P x ∧ Q y ∧ w = x ++ y

def star (P : Lang A) : Lang A :=
  fun w => ∃ xs : List (List A), (∀ x ∈ xs, P x) ∧ w = xs.flatten

inductive Reg : Lang A → Prop where
  | empty : Reg (fun _ => False)
  | eps : Reg (fun w => w = [])
  | atom (a : A) : Reg (fun w => w = [a])
  | union {P Q : Lang A} : Reg P → Reg Q → Reg (fun w => P w ∨ Q w)
  | cat {P Q : Lang A} : Reg P → Reg Q → Reg (LT.cat P Q)
  | star {P : Lang A} : Reg P → Reg (LT.star P)

structure Machine (A : Type) where
  Q : Type
  states : List Q
  full : ∀ q, q ∈ states
  init : Q
  step : Q → A → Q

def Machine.run (M : Machine A) (w : List A) : M.Q := w.foldl M.step M.init

end LT

/-! ## Recognition -/

/-!
Finite recognition without Mathlib.  The states of a machine are explicitly
listed. For concatenation we retain the set of all states of the second machine
reachable after some accepted prefix, including a possible cut at the end.
No transition requires a distinguished or unique factorization of the input.
-/
namespace LT
variable {A : Type}

def Recognized (P : Lang A) : Prop :=
  ∃ M : Machine A, ∀ x y, M.run x = M.run y → (P x ↔ P y)

namespace Determinization

private def Listed (Q : Type) : Prop := ∃ l : List Q, ∀ q, q ∈ l

private theorem listedProp : Listed Prop := by
  refine ⟨[True,False], ?_⟩
  intro p
  by_cases h : p <;> simp [h]

private theorem listedProd {R S : Type} (r : Listed R) (s : Listed S) :
    Listed (R × S) := by
  obtain ⟨rs,hr⟩ := r
  obtain ⟨ss,hs⟩ := s
  refine ⟨rs.flatMap (fun x => ss.map (fun y => (x,y))), ?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,hr x,List.mem_map.mpr ⟨y,hs y,rfl⟩⟩

-- List representatives of all predicates restricted to the enumerated points.
private theorem onPoints {Q : Type} (xs : List Q) :
    ∃ l : List (Q → Prop), ∀ f : Q → Prop, ∃ p ∈ l, ∀ q ∈ xs, p q ↔ f q := by
  classical
  induction xs with
  | nil =>
    refine ⟨[fun _ => False], fun _ => ⟨fun _ => False, by simp, ?_⟩⟩
    simp
  | cons x xs ih =>
    obtain ⟨l,hl⟩ := ih
    let yes := fun (p : Q → Prop) (q : Q) => q = x ∨ p q
    let no := fun (p : Q → Prop) (q : Q) => q ≠ x ∧ p q
    refine ⟨l.map yes ++ l.map no, ?_⟩
    intro f
    obtain ⟨p,hp,he⟩ := hl f
    by_cases h : f x
    · refine ⟨yes p,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)),?_⟩
      intro q hq
      by_cases e : q = x
      · simp [yes,e,h]
      · have hmem : q ∈ xs := by simpa [e] using hq
        simpa [yes,e] using he q hmem
    · refine ⟨no p,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)),?_⟩
      intro q hq
      by_cases e : q = x
      · simp [no,e,h]
      · have hmem : q ∈ xs := by simpa [e] using hq
        simpa [no,e] using he q hmem

private theorem listedPow (M : Machine A) : Listed (M.Q → Prop) := by
  obtain ⟨l,h⟩ := onPoints M.states
  refine ⟨l, ?_⟩
  intro f
  obtain ⟨p,hp,he⟩ := h f
  have e : p = f := funext fun q => propext (he q (M.full q))
  rw [← e]
  exact hp

-- Any finite right-invariant code can be used as the state of a Moore machine.
private theorem realize {Q : Type} {P : Lang A} (fin : Listed Q) (c : List A → Q)
    (stable : ∀ x y, c x = c y → ∀ a, c (x ++ [a]) = c (y ++ [a]))
    (out : ∀ x y, c x = c y → (P x ↔ P y)) : Recognized P := by
  classical
  obtain ⟨states,full⟩ := fin
  let step : Q → A → Q := fun q a =>
    if h : ∃ w, c w = q then c (Classical.choose h ++ [a]) else q
  have hs (x : List A) (a : A) : step (c x) a = c (x ++ [a]) := by
    have h : ∃ w, c w = c x := ⟨x,rfl⟩
    simp only [step,dite_eq_left h]
    exact stable _ _ (Classical.choose_spec h) a
  have hf (x w : List A) : w.foldl step (c x) = c (x ++ w) := by
    induction w generalizing x with
    | nil => simp
    | cons a w ih =>
      rw [List.foldl_cons,hs,ih]
      simp
  let M : Machine A := ⟨Q,states,full,c [],step⟩
  have hr (w : List A) : M.run w = c w := by
    change w.foldl step (c []) = c w
    simpa using hf [] w
  refine ⟨M, ?_⟩
  intro x y h
  rw [hr,hr] at h
  exact out x y h

private theorem stepAppend (M : Machine A) (w : List A) (a : A) :
    M.run (w ++ [a]) = M.step (M.run w) a := by
  simp [Machine.run,List.foldl_append]

-- The last letter belongs to the right factor whenever that factor is nonempty.
private theorem lastCut {w u v : List A} {a : A}
    (h : w ++ [a] = u ++ v) (hv : v ≠ []) :
    ∃ z, v = z ++ [a] ∧ w = u ++ z := by
  cases e : v.reverse with
  | nil =>
    have he := congrArg List.reverse e
    simp at he
    exact False.elim (hv he)
  | cons b t =>
    have he := congrArg List.reverse h
    simp [e] at he
    obtain ⟨rfl,he⟩ := he
    refine ⟨t.reverse,?_,?_⟩
    · simpa using congrArg List.reverse e
    · simpa using congrArg List.reverse he

private def front (P : Lang A) (M : Machine A) (w : List A) (q : M.Q) : Prop :=
  ∃ u v, P u ∧ M.run v = q ∧ w = u ++ v

private theorem move {P : Lang A} {M : Machine A} {x y : List A} {a : A}
    (e : front P M x = front P M y)
    (h : P (x ++ [a]) → P (y ++ [a])) :
    ∀ q, front P M (x ++ [a]) q → front P M (y ++ [a]) q := by
  rintro q ⟨u,v,hu,hv,hw⟩
  by_cases b : v = []
  · subst v
    rw [List.append_nil] at hw
    subst u
    exact ⟨y ++ [a],[],h hu,hv,(List.append_nil _).symm⟩
  obtain ⟨z,rfl,hz⟩ := lastCut hw b
  have f : front P M y (M.run z) := by
    rw [← e]
    exact ⟨u,z,hu,rfl,hz⟩
  obtain ⟨s,t,hs,ht,hy⟩ := f
  refine ⟨s,t ++ [a],hs,?_,by simp [hy]⟩
  rw [stepAppend,ht,← stepAppend,hv]

private theorem frontNext {P : Lang A} {M : Machine A} {x y : List A} {a : A}
    (e : front P M x = front P M y)
    (h : P (x ++ [a]) ↔ P (y ++ [a])) :
    front P M (x ++ [a]) = front P M (y ++ [a]) :=
  funext fun q => propext ⟨move e h.mp q,move e.symm h.mpr q⟩

private theorem transfer {P Q : Lang A} {M : Machine A} {x y : List A}
    (r : ∀ u v, M.run u = M.run v → (Q u ↔ Q v))
    (e : front P M x = front P M y) (h : cat P Q x) : cat P Q y := by
  obtain ⟨u,v,hu,hv,hw⟩ := h
  have f : front P M y (M.run v) := by
    rw [← e]
    exact ⟨u,v,hu,rfl,hw⟩
  obtain ⟨s,t,hs,ht,hy⟩ := f
  exact ⟨s,t,hs,(r t v ht).mpr hv,hy⟩

end Determinization
open Determinization

theorem recognize_cat {P Q : Lang A} (hP : Recognized P) (hQ : Recognized Q) :
    Recognized (cat P Q) := by
  obtain ⟨N,r⟩ := hP
  obtain ⟨M,s⟩ := hQ
  refine realize (listedProd ⟨N.states,N.full⟩ (listedPow M))
    (fun w => (N.run w,front P M w)) ?_ ?_
  · intro x y e a
    have hn : N.run (x ++ [a]) = N.run (y ++ [a]) := by
      rw [stepAppend,stepAppend,show N.run x = N.run y from congrArg Prod.fst e]
    exact Prod.ext hn (frontNext (congrArg Prod.snd e) (r _ _ hn))
  · intro x y e
    have ef : front P M x = front P M y := congrArg Prod.snd e
    exact ⟨transfer s ef, transfer s ef.symm⟩

theorem recognize_empty : Recognized (A := A) (fun _ => False) := by
  refine realize listedProp (fun _ => False) ?_ ?_
  · intros; rfl
  · intros; exact Iff.rfl

theorem recognize_eps : Recognized (A := A) (fun w => w = []) := by
  refine realize listedProp (fun w => w = []) ?_ ?_
  · intro x y _ a
    simp
  · intro x y e
    exact Iff.of_eq e

theorem recognize_atom (b : A) : Recognized (fun w => w = [b]) := by
  refine realize (listedProd listedProp listedProp) (fun w => (w = [],w = [b])) ?_ ?_
  · intro x y h a
    have e : x = [] ↔ y = [] := Iff.of_eq (congrArg Prod.fst h)
    apply Prod.ext
    · simp
    · change (x ++ [a] = [b]) = (y ++ [a] = [b])
      have hx (w : List A) : w ++ [a] = [b] ↔ w = [] ∧ a = b := by
        cases w <;> simp
      exact propext (by rw [hx,hx,e])
  · intro x y e
    exact Iff.of_eq (congrArg Prod.snd e)

theorem recognize_union {P Q : Lang A} (hP : Recognized P) (hQ : Recognized Q) :
    Recognized (fun w => P w ∨ Q w) := by
  obtain ⟨N,r⟩ := hP
  obtain ⟨M,s⟩ := hQ
  refine realize (listedProd ⟨N.states,N.full⟩ ⟨M.states,M.full⟩)
    (fun w => (N.run w,M.run w)) ?_ ?_
  · intro x y e a
    have hn : N.run x = N.run y := congrArg Prod.fst e
    have hm : M.run x = M.run y := congrArg Prod.snd e
    exact Prod.ext (by change N.run _ = N.run _; rw [stepAppend,stepAppend,hn])
      (by change M.run _ = M.run _; rw [stepAppend,stepAppend,hm])
  · intro x y e
    exact or_congr (r x y (congrArg Prod.fst e)) (s x y (congrArg Prod.snd e))

namespace Determinization

-- Find the last nonempty block even when the language contains ε.
private theorem lastBlock {P : Lang A} (xs : List (List A))
    (h : ∀ x ∈ xs, P x) (hne : xs.flatten ≠ []) :
    ∃ u v, star P u ∧ P v ∧ v ≠ [] ∧ xs.flatten = u ++ v := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    have hx : P x := h x (by simp)
    by_cases ht : xs.flatten = []
    · have e : star P [] := ⟨[],by simp,rfl⟩
      exact ⟨[],x,e,hx,by simpa [ht] using hne, by simp [ht]⟩
    · obtain ⟨u,v,⟨us,hu,rfl⟩,hv,hnv,he⟩ :=
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ht
      have hall : ∀ y ∈ x :: us, P y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h'
        · exact hx
        · exact hu y h'
      exact ⟨(x :: us).flatten,v,⟨x :: us,hall,rfl⟩,hv,hnv,by simp [he]⟩

private theorem starStep (P : Lang A) (w : List A) (a : A) :
    star P (w ++ [a]) ↔ cat (star P) (fun v => P (v ++ [a])) w := by
  constructor
  · rintro ⟨xs,hxs,e⟩
    have hne : xs.flatten ≠ [] := by rw [← e]; simp
    obtain ⟨u,v,hu,hv,hne,he⟩ := lastBlock xs hxs hne
    obtain ⟨z,rfl,hz⟩ := lastCut (e.trans he) hne
    exact ⟨u,z,hu,hv,hz⟩
  · rintro ⟨u,v,⟨xs,hxs,rfl⟩,hv,rfl⟩
    refine ⟨xs ++ [v ++ [a]], ?_, by simp⟩
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hxs y h
    · rw [List.mem_singleton.mp h]
      exact hv

end Determinization

theorem recognize_star {P : Lang A} (hP : Recognized P) :
    Recognized (star P) := by
  obtain ⟨M,r⟩ := hP
  refine realize (listedProd listedProp (listedPow M))
    (fun w => (star P w,front (star P) M w)) ?_ ?_
  · intro x y e a
    have ef : front (star P) M x = front (star P) M y := congrArg Prod.snd e
    have rn (u v : List A) (h : M.run u = M.run v) : P (u ++ [a]) ↔ P (v ++ [a]) :=
      r _ _ (by rw [stepAppend,stepAppend,h])
    have eq : star P (x ++ [a]) ↔ star P (y ++ [a]) := by
      rw [starStep,starStep]
      exact ⟨transfer (Q := fun v => P (v ++ [a])) rn ef,
        transfer (Q := fun v => P (v ++ [a])) rn ef.symm⟩
    exact Prod.ext (propext eq) (frontNext ef eq)
  · intro x y e
    exact Iff.of_eq (congrArg Prod.fst e)

/-- Every language in the inductive grammar admits a finite deterministic
recognizer. The theorem is extensional, with no finite alphabet hypothesis. -/
theorem recognize {P : Lang A} (h : Reg P) :
    ∃ M : Machine A, ∀ x y, M.run x = M.run y → (P x ↔ P y) := by
  change Recognized P
  induction h with
  | empty => exact recognize_empty
  | eps => exact recognize_eps
  | atom a => exact recognize_atom a
  | union _ _ h k => exact recognize_union h k
  | cat _ _ h k => exact recognize_cat h k
  | star _ h => exact recognize_star h

end LT

/-! ## Product -/

/-!
The product remembers the internal states of the individual recognizers, not
merely the vector of their current acceptance decisions. Witness words are
only required at reachable states.
-/
namespace LT

namespace ProductMachine
variable {A : Type}

noncomputable def pair (M N : Machine A) : Machine A where
  Q := M.Q × N.Q
  states := M.states.flatMap fun q => N.states.map fun r => (q,r)
  full := by
    rintro ⟨q,r⟩
    exact List.mem_flatMap.mpr ⟨q,M.full q,List.mem_map.mpr ⟨r,N.full r,rfl⟩⟩
  init := (M.init,N.init)
  step := fun s a => (M.step s.1 a,N.step s.2 a)

theorem pairRun (M N : Machine A) (w : List A) :
    (pair M N).run w = (M.run w,N.run w) := by
  have h (q : M.Q) (r : N.Q) :
      w.foldl (pair M N).step (q,r) = (w.foldl M.step q,w.foldl N.step r) := by
    induction w generalizing q r with
    | nil => rfl
    | cons a w ih =>
      exact ih (M.step q a) (N.step r a)
  exact h M.init N.init

end ProductMachine

theorem finiteProduct {A : Type} (C : List (Lang A)) (h : ∀ U ∈ C, Recognized U) :
    ∃ M : Machine A, ∀ x y, M.run x = M.run y → ∀ U ∈ C, (U x ↔ U y) := by
  induction C with
  | nil =>
    obtain ⟨M,_⟩ := recognize_empty (A := A)
    exact ⟨M,by simp⟩
  | cons U C ih =>
    obtain ⟨M,hm⟩ := h U (by simp)
    obtain ⟨N,hn⟩ := ih (fun V hv => h V (List.mem_cons_of_mem _ hv))
    refine ⟨ProductMachine.pair M N, ?_⟩
    intro x y e V hv
    rw [ProductMachine.pairRun,ProductMachine.pairRun] at e
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hm x y (congrArg Prod.fst e)
    · exact hn x y (congrArg Prod.snd e) V hv

theorem representatives {A : Type} (M : Machine A) :
    ∃ rep : M.Q → List A, ∀ w, M.run (rep (M.run w)) = M.run w := by
  classical
  refine ⟨fun q => if h : ∃ w, M.run w = q then Classical.choose h else [], ?_⟩
  intro w
  have h : ∃ x, M.run x = M.run w := ⟨w,rfl⟩
  simp only [dite_eq_left h]
  exact Classical.choose_spec h

end LT

/-! ## Support -/

/-!
Support fibers. A positive-support relation is a Boolean matrix. Its
next-letter update only needs relational composition. A finite listing of
the state set therefore suffices, even without a decidable equality test
or a supplied enumeration of the semigroup of reachable matrices.
-/
namespace LT
open Determinization

theorem recognizeSupport {A Q : Type} (qs : List Q) (full : ∀ i, i ∈ qs)
    (S : List A → Q → Q → Prop)
    («next» : ∀ w a i j, S (w ++ [a]) i j ↔ ∃ k, S w i k ∧ S [a] k j)
    (accept : (Q → Q → Prop) → Prop) : Recognized (fun w => accept (S w)) := by
  have hs : Listed Q := ⟨qs,full⟩
  obtain ⟨pairs,hpairs⟩ := listedProd hs hs
  obtain ⟨ps,hps⟩ := onPoints pairs
  have fin : Listed (Q → Q → Prop) := by
    refine ⟨ps.map (fun p i j => p (i,j)), ?_⟩
    intro R
    obtain ⟨p,hp,he⟩ := hps (fun ij => R ij.1 ij.2)
    refine List.mem_map.mpr ⟨p,hp,?_⟩
    exact funext fun i => funext fun j => propext (he (i,j) (hpairs (i,j)))
  refine realize fin S ?_ ?_
  · intro x y e a
    funext i j
    apply propext
    rw [«next»,«next»,e]
  · intro x y e
    exact Iff.of_eq (congrArg accept e)

end LT

/-! ## Cover -/

/-! One-sided covers: the *centre* word has a derivation. No derivation is
required for another word matched by its language. The regular-language
operations in this section are parameters, discharged by the DFA proofs. -/
namespace LT
variable {A D : Type}

structure Distance (A : Type) where
  dist : List A → List A → ℝ
  self : ∀ w, dist w w = 0
  triangle : ∀ u v w, dist u w ≤ dist u v + dist v w
  append : ∀ a b c d, dist (a ++ b) (c ++ d) ≤ dist a c + dist b d

structure Blocks (A D : Type) where
  letters : List A
  allLetters : ∀ a, a ∈ letters
  labels : List D
  allLabels : ∀ d, d ∈ labels
  good : D → Lang A
  gap : D → Lang A
  intoGap : ∀ d (xs : List (List A)), xs ≠ [] →
    (∀ x ∈ xs, good d x) → gap d xs.flatten

/-- Tree skeleton. The tag of a wide node describes its children.
The common support and the lower bounds are used only by the window law. -/
def Tree (B : Blocks A D) : Nat → Lang A
  | 0 => fun w => w = [] ∨ ∃ a, w = [a]
  | h+1 => fun w =>
    (w = [] ∨ ∃ a, w = [a]) ∨
    (∃ x y, Tree B h x ∧ Tree B h y ∧ w = x ++ y) ∨
    (∃ d, ∃ xs : List (List A), 3 ≤ xs.length ∧
      (∀ x ∈ xs, B.good d x ∧ Tree B h x) ∧ w = xs.flatten)

/-- A fixed prefix and suffix shield a (possibly different) middle. -/
def Window (B : Blocks A D) (E : Distance A) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ K : Nat, 2 ≤ K ∧
    ∀ d (ls rs : List (List A)), ls.length = K → rs.length = K →
    (∀ x ∈ ls, B.good d x) → (∀ x ∈ rs, B.good d x) →
    ∀ u v, B.gap d u → B.gap d v →
    E.dist (ls.flatten ++ (u ++ rs.flatten))
      (ls.flatten ++ (v ++ rs.flatten)) ≤ t

structure Rules (B : Blocks A D) (R : Lang A → Prop) : Prop where
  eps : R (fun w => w = [])
  atom : ∀ a, R (fun w => w = [a])
  gap : ∀ d, R (B.gap d)
  cat : ∀ {P Q}, R P → R Q → R (LT.cat P Q)

def Hit (E : Distance A) (C : List (Lang A)) (t : ℝ) (w : List A) :=
  ∃ U ∈ C, U w ∧ ∀ v, U v → E.dist w v ≤ t

def Covered (R : Lang A → Prop) (E : Distance A) (L : Lang A) (t : ℝ) :=
  ∃ C : List (Lang A), (∀ U ∈ C, R U) ∧ ∀ w, L w → Hit E C t w

noncomputable def joints (C F : List (Lang A)) : List (Lang A) :=
  C.flatMap (fun U => F.map (fun V => cat U V))

variable {B : Blocks A D} {R : Lang A → Prop} {E : Distance A}

theorem memJoint {C F : List (Lang A)} {U V : Lang A}
    (a : U ∈ C) (b : V ∈ F) : cat U V ∈ joints C F :=
  List.mem_flatMap.mpr ⟨U, a, List.mem_map.mpr ⟨V, b, rfl⟩⟩

theorem jointRule (g : Rules B R) {C F : List (Lang A)}
    (a : ∀ U ∈ C, R U) (b : ∀ V ∈ F, R V) :
    ∀ W ∈ joints C F, R W := by
  intro W h
  obtain ⟨U,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨V,hv,rfl⟩ := List.mem_map.mp h
  exact g.cat (a U hu) (b V hv)

theorem hitCat {C F : List (Lang A)} {t : ℝ} {x y : List A}
    (hx : Hit E C (t/2) x) (hy : Hit E F (t/2) y) :
    Hit E (joints C F) t (x ++ y) := by
  obtain ⟨U,hu,ux,ax⟩ := hx
  obtain ⟨V,hv,vy,ay⟩ := hy
  refine ⟨cat U V, memJoint hu hv, ⟨x,y,ux,vy,rfl⟩, ?_⟩
  rintro _ ⟨p,q,hp,hq,rfl⟩
  have h1 := E.append x y p q
  have h2 := ax p hp
  have h3 := ay q hq
  grind

theorem combine {L N : Lang A} {t : ℝ}
    (a : Covered R E L t) (b : Covered R E N t) :
    Covered R E (fun w => L w ∨ N w) t := by
  obtain ⟨C,hC,c⟩ := a
  obtain ⟨F,hF,f⟩ := b
  refine ⟨C ++ F, List.forall_mem_append.mpr ⟨hC,hF⟩, ?_⟩
  rintro w (hl|hn)
  · obtain ⟨U,hu,h⟩ := c w hl
    exact ⟨U,List.mem_append.mpr (.inl hu),h⟩
  · obtain ⟨U,hu,h⟩ := f w hn
    exact ⟨U,List.mem_append.mpr (.inr hu),h⟩

theorem leaves (g : Rules B R) (E : Distance A) (t : ℝ) (ht : 0 < t) :
    Covered R E (fun w => w = [] ∨ ∃ a, w = [a]) t := by
  let single : A → Lang A := fun a w => w = [a]
  refine ⟨(fun w => w = []) :: B.letters.map single, ?_, ?_⟩
  · intro U h
    rcases List.mem_cons.mp h with rfl | h
    · exact g.eps
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact g.atom a
  · rintro _ (rfl|⟨a,rfl⟩)
    · refine ⟨fun w => w = [], List.mem_cons.mpr (.inl rfl), rfl, ?_⟩
      intro v hv
      rw [show v = [] from hv, E.self]
      exact le_of_lt ht
    · refine ⟨single a, List.mem_cons.mpr (.inr (List.mem_map.mpr
        ⟨a,B.allLetters a,rfl⟩)), rfl, ?_⟩
      intro v hv
      rw [show v = [a] from hv, E.self]
      exact le_of_lt ht

def Bounded (L : Lang A) (n : Nat) : Lang A :=
  fun w => ∃ xs : List (List A), xs.length ≤ n ∧
    (∀ x ∈ xs, L x) ∧ w = xs.flatten

/-- Covers all concatenations of at most n lower-level words, including
the zero-block list. Empty *blocks* count towards n. -/
theorem boundedCover (g : Rules B R) {L : Lang A}
    (lower : ∀ t, 0 < t → Covered R E L t) (n : Nat) :
    ∀ t, 0 < t → Covered R E (Bounded L n) t := by
  induction n with
  | zero =>
    intro t ht
    refine ⟨[fun w => w = []], ?_, ?_⟩
    · intro U h
      rw [List.mem_singleton.mp h]
      exact g.eps
    · rintro _ ⟨xs,len,_,rfl⟩
      have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      refine ⟨fun w => w = [], List.mem_singleton.mpr rfl, rfl, ?_⟩
      intro v hv
      rw [show v = [] from hv]
      change E.dist [] [] ≤ t
      rw [E.self]
      exact le_of_lt ht
  | succ n ih =>
    intro t ht
    have hp : 0 < t/2 := by grind
    obtain ⟨C,hC,c⟩ := lower (t/2) hp
    obtain ⟨F,hF,f⟩ := ih (t/2) hp
    refine ⟨(fun w => w = []) :: joints C F, List.forall_mem_cons.mpr
      ⟨g.eps, jointRule g hC hF⟩, ?_⟩
    rintro _ ⟨xs,len,ok,rfl⟩
    cases xs with
    | nil =>
      refine ⟨fun w => w = [], List.mem_cons.mpr (.inl rfl), rfl, ?_⟩
      intro v hv
      rw [show v = [] from hv]
      change E.dist [] [] ≤ t
      rw [E.self]
      exact le_of_lt ht
    | cons x xs =>
      have hs := List.forall_mem_cons.mp ok
      have len' : xs.length ≤ n := by simpa using len
      obtain ⟨U,hu,h⟩ := hitCat (t := t) (c x hs.1)
        (f xs.flatten ⟨xs,len',hs.2,rfl⟩)
      exact ⟨U, List.mem_cons.mpr (.inr hu), h⟩

/-- Split by *block count*. No assumption on the length of an individual block. -/
theorem splitLong {X : Type} (xs : List X) (K : Nat) (more : 2*K < xs.length) :
    ∃ ls ms rs, xs = ls ++ (ms ++ rs) ∧ ls.length = K ∧
      rs.length = K ∧ ms ≠ [] := by
  refine ⟨xs.take K, (xs.drop K).take (xs.length - 2*K),
    (xs.drop K).drop (xs.length - 2*K), ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [List.length_drop, List.length_drop]; omega
  · intro h
    have h0 := congrArg List.length h
    rw [List.length_take, List.length_drop, List.length_nil] at h0
    omega

theorem longHit {C : List (Lang A)} {t : ℝ} {x y m : List A} {d : D}
    (hx : Hit E C (t/4) x) (hy : Hit E C (t/4) y)
    (hm : B.gap d m)
    (small : ∀ v, B.gap d v →
      E.dist (x ++ (m ++ y)) (x ++ (v ++ y)) ≤ t/2) :
    Hit E (joints C (joints (B.labels.map B.gap) C)) t (x ++ (m ++ y)) := by
  obtain ⟨U,hu,ux,ax⟩ := hx
  obtain ⟨V,hv,vy,ay⟩ := hy
  have hd : B.gap d ∈ B.labels.map B.gap := List.mem_map.mpr ⟨d,B.allLabels d,rfl⟩
  refine ⟨cat U (cat (B.gap d) V), memJoint hu (memJoint hd hv),
    ⟨x,m ++ y,ux,⟨m,y,hm,vy,rfl⟩,rfl⟩, ?_⟩
  rintro _ ⟨p,_,hp,⟨v,q,hv',hq,rfl⟩,rfl⟩
  have h1 := small v hv'
  have h2 := E.triangle (x ++ (m ++ y)) (x ++ (v ++ y)) (p ++ (v ++ q))
  have h3 := E.append x (v ++ y) p (v ++ q)
  have h4 := E.append v y v q
  rw [E.self] at h4
  have h5 := ax p hp
  have h6 := ay q hq
  grind

theorem wideCover (g : Rules B R) (shield : Window B E) {L : Lang A}
    (lower : ∀ t, 0 < t → Covered R E L t) (t : ℝ) (ht : 0 < t) :
    Covered R E (fun w => ∃ d, ∃ xs : List (List A), 3 ≤ xs.length ∧
      (∀ x ∈ xs, B.good d x ∧ L x) ∧ w = xs.flatten) t := by
  obtain ⟨K,_,bound⟩ := shield (t/2) (by grind)
  obtain ⟨S,hS,cS⟩ := boundedCover g lower (2*K) t ht
  obtain ⟨C,hC,cC⟩ := boundedCover g lower K (t/4) (by grind)
  have hG : ∀ U ∈ B.labels.map B.gap, R U := by
    intro U hU
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hU
    exact g.gap d
  refine ⟨S ++ joints C (joints (B.labels.map B.gap) C),
    List.forall_mem_append.mpr ⟨hS, jointRule g hC (jointRule g hG hC)⟩, ?_⟩
  rintro _ ⟨d,xs,_,kids,rfl⟩
  by_cases le : xs.length ≤ 2*K
  · obtain ⟨U,hu,h⟩ := cS xs.flatten ⟨xs,le,fun x hx => (kids x hx).2,rfl⟩
    exact ⟨U,List.mem_append.mpr (.inl hu),h⟩
  · obtain ⟨ls,ms,rs,rfl,hl,hr,ne⟩ := splitLong xs K (by omega)
    obtain ⟨kl,kmr⟩ := List.forall_mem_append.mp kids
    obtain ⟨km,kr⟩ := List.forall_mem_append.mp kmr
    have left := cC ls.flatten ⟨ls,by omega,fun x hx => (kl x hx).2,rfl⟩
    have right := cC rs.flatten ⟨rs,by omega,fun x hx => (kr x hx).2,rfl⟩
    have mid := B.intoGap d ms ne (fun x hx => (km x hx).1)
    have cut := bound d ls rs hl hr (fun x hx => (kl x hx).1)
      (fun x hx => (kr x hx).1)
    obtain ⟨U,hu,h⟩ := longHit (t := t) left right mid
      (fun v hv => cut ms.flatten v mid hv)
    rw [List.flatten_append, List.flatten_append]
    exact ⟨U,List.mem_append.mpr (.inr hu),h⟩

theorem treeCover (g : Rules B R) (shield : Window B E) (h : Nat) :
    ∀ t, 0 < t → Covered R E (Tree B h) t := by
  induction h with
  | zero => exact leaves g E
  | succ h ih =>
    intro t ht
    rw [Tree]
    apply combine (leaves g E t ht)
    apply combine _ (wideCover g shield ih t ht)
    obtain ⟨C,hC,c⟩ := ih (t/2) (by grind)
    refine ⟨joints C C, jointRule g hC hC, ?_⟩
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact hitCat (c x hx) (c y hy)

end LT

/-! ## Readout -/

/-! From semantic hits to one deterministic machine and to strict-gap
separation. The table entry is itself a word reaching the same state. -/
namespace LT
variable {A D : Type} {B : Blocks A D} {E : Distance A}

def Uniform (E : Distance A) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ M : Machine A, ∃ rep : M.Q → List A,
    (∀ w, M.run (rep (M.run w)) = M.run w) ∧
    ∀ w, E.dist w (rep (M.run w)) < t ∧ E.dist (rep (M.run w)) w < t

theorem regularRules (gap : ∀ d, Recognized (B.gap d)) : Rules B Recognized :=
  ⟨recognize_eps, recognize_atom, gap, recognize_cat⟩

theorem uniform_of_tree (gap : ∀ d, Recognized (B.gap d)) (shield : Window B E)
    (height : ∃ h, ∀ w, Tree B h w) : Uniform E := by
  obtain ⟨h,hh⟩ := height
  intro t ht
  obtain ⟨C,hC,c⟩ := treeCover (regularRules gap) shield h (t/2) (by grind)
  obtain ⟨M,hM⟩ := finiteProduct C hC
  obtain ⟨rep,hr⟩ := representatives M
  refine ⟨M,rep,hr,?_⟩
  have same : ∀ a b, M.run a = M.run b → E.dist a b < t := by
    intro a b he
    obtain ⟨U,hu,ha,small⟩ := c a (hh a)
    exact Std.lt_of_le_of_lt (small b ((hM a b he U hu).mp ha)) (by grind)
  exact fun w => ⟨same _ _ (hr w).symm, same _ _ (hr w)⟩

/-- Finite-state simultaneous approximation of an arbitrary indexed family
of observables. In particular the index can be a pair of states. -/
theorem simultaneous {I : Type} (u : Uniform E)
    (f : List A → I → ℝ)
    (lip : ∀ x y i, f x i - f y i ≤ E.dist x y)
    (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ out : M.Q → I → ℝ,
      ∀ w i, f w i - t < out (M.run w) i ∧ out (M.run w) i < f w i + t := by
  obtain ⟨M,rep,_,close⟩ := u t ht
  refine ⟨M,fun q => f (rep q),?_⟩
  intro w i
  have hd := close w
  have h₁ := lip w (rep (M.run w)) i
  have h₂ := lip (rep (M.run w)) w i
  dsimp
  grind

def Separates (f : List A → ℝ) (x y : ℝ) : Prop :=
  ∃ L : Lang A, Recognized L ∧
    (∀ w, x + y ≤ f w → L w) ∧ (∀ w, L w → x < f w)

theorem threshold (u : Uniform E) (f : List A → ℝ)
    (lip : ∀ a b, f a - f b ≤ E.dist a b)
    (x y : ℝ) (hy : 0 < y) : Separates f x y := by
  obtain ⟨M,rep,_,close⟩ := u (y/4) (by grind)
  let L : Lang A := fun w => x + y/2 < f (rep (M.run w))
  refine ⟨L,⟨M,?_⟩,?_,?_⟩
  · intro a b he
    unfold L
    rw [he]
  · intro w hw
    have hd := close w
    have h1 := lip w (rep (M.run w))
    unfold L
    grind
  · intro w hw
    have hd := close w
    have h2 := lip (rep (M.run w)) w
    unfold L at hw
    grind

end LT

/-! ## Bounds -/

/-! Backwards Markov operators on tests bounded by 1 in absolute value.
All single-block estimates are stated explicitly. The two-sided estimate
for arbitrary middle words is proved, rather than assumed here. -/
namespace LT
variable {A D F Q : Type}

def rate (r : ℝ) : Nat → ℝ
  | 0 => 1
  | n+1 => r * rate r n

theorem rate_nn {r : ℝ} (hr : 0 ≤ r) (n : Nat) : 0 ≤ rate r n := by
  induction n with
  | zero => rw [rate]; norm_num
  | succ n ih =>
    rw [rate]
    exact mul_nonneg hr ih

structure Action (A D F Q : Type) where
  act : List A → F → F
  val : F → Q → ℝ
  same : D → Q → Q → Prop
  nilAct : ∀ f, act [] f = f
  catAct : ∀ x y f, act (x ++ y) f = act x (act y f)
  span : ∀ f g i j, val f i - val g j ≤ 2

def Osc (T : Action A D F Q) (d : D) (f : F) (b : ℝ) : Prop :=
  ∀ i j, T.same d i j → T.val f i - T.val f j ≤ b

def ClosedBound (T : Action A D F Q) (d : D) (f g : F) (b : ℝ) : Prop :=
  ∀ i, T.same d i i → T.val f i - T.val g i ≤ b

def Everywhere (T : Action A D F Q) (f g : F) (b : ℝ) : Prop :=
  ∀ i, T.val f i - T.val g i ≤ b

/-- 'same d i j' means membership of one closed class (false on transient
states). The laws concern one child at a time, or a class-preserving gap.
In the stochastic interpretation r = 1 - δ. -/
structure LocalLaws (B : Blocks A D) (E : Distance A) (T : Action A D F Q)
    (r : ℝ) : Prop where
  nn : 0 ≤ r
  dual : ∀ x y b, (∀ f, Everywhere T (T.act x f) (T.act y f) b) →
    E.dist x y ≤ b
  mix : ∀ d x, B.good d x → ∀ f b, 0 ≤ b → Osc T d f b →
    Osc T d (T.act x f) (r*b)
  gap : ∀ d u v, B.gap d u → B.gap d v → ∀ f b, Osc T d f b →
    ClosedBound T d (T.act u f) (T.act v f) b
  stay : ∀ d x, B.good d x → ∀ f g b, ClosedBound T d f g b →
    ClosedBound T d (T.act x f) (T.act x g) b
  lose : ∀ d x, B.good d x → ∀ f g b c, 0 ≤ c →
    ClosedBound T d f g b → Everywhere T f g (b+c) →
    Everywhere T (T.act x f) (T.act x g) (b+r*c)

variable {B : Blocks A D} {E : Distance A} {T : Action A D F Q} {r : ℝ}

theorem suffixMix (law : LocalLaws B E T r) (d : D) (xs : List (List A))
    (good : ∀ x ∈ xs, B.good d x) (f : F) :
    Osc T d (T.act xs.flatten f) (2 * rate r xs.length) := by
  induction xs with
  | nil =>
    rw [List.flatten_nil, List.length_nil, T.nilAct, rate, mul_one]
    exact fun i j _ => T.span f f i j
  | cons x xs ih =>
    obtain ⟨gx,gs⟩ := List.forall_mem_cons.mp good
    rw [List.flatten_cons, T.catAct, List.length_cons, rate]
    have hn : 0 ≤ 2 * rate r xs.length := mul_nonneg (by norm_num) (rate_nn law.nn _)
    have he : 2 * (r * rate r xs.length) = r * (2 * rate r xs.length) := by
      rw [← mul_assoc, mul_comm 2 r, mul_assoc]
    rw [he]
    exact law.mix d x gx _ _ hn (ih gs)

theorem prefixLoss (law : LocalLaws B E T r) (d : D) (xs : List (List A))
    (good : ∀ x ∈ xs, B.good d x) (f g : F) (b : ℝ) (hb : 0 ≤ b)
    (closed : ClosedBound T d f g b) :
    ClosedBound T d (T.act xs.flatten f) (T.act xs.flatten g) b ∧
    Everywhere T (T.act xs.flatten f) (T.act xs.flatten g) (b + 2 * rate r xs.length) := by
  induction xs with
  | nil =>
    rw [List.flatten_nil, List.length_nil, T.nilAct, T.nilAct, rate, mul_one]
    refine ⟨closed,?_⟩
    intro i
    have h := T.span f g i i
    grind
  | cons x xs ih =>
    obtain ⟨gx,gs⟩ := List.forall_mem_cons.mp good
    obtain ⟨hc,ha⟩ := ih gs
    rw [List.flatten_cons, T.catAct, T.catAct, List.length_cons, rate]
    have hn : 0 ≤ 2 * rate r xs.length := mul_nonneg (by norm_num) (rate_nn law.nn _)
    have he : 2 * (r * rate r xs.length) = r * (2 * rate r xs.length) := by
      rw [← mul_assoc, mul_comm 2 r, mul_assoc]
    rw [he]
    exact ⟨law.stay d x gx _ _ b hc, law.lose d x gx _ _ b _ hn hc ha⟩

theorem replaceMiddle (law : LocalLaws B E T r) (d : D)
    (ls rs : List (List A)) (left : ∀ x ∈ ls, B.good d x)
    (right : ∀ x ∈ rs, B.good d x) (u v : List A) (hu : B.gap d u) (hv : B.gap d v) :
    E.dist (ls.flatten ++ (u ++ rs.flatten)) (ls.flatten ++ (v ++ rs.flatten))
      ≤ 2 * rate r rs.length + 2 * rate r ls.length := by
  apply law.dual
  intro f
  rw [T.catAct, T.catAct, T.catAct, T.catAct]
  have h := suffixMix law d rs right f
  have hg := law.gap d u v hu hv _ _ h
  exact (prefixLoss law d ls left _ _ _ (mul_nonneg (by norm_num) (rate_nn law.nn _)) hg).2

def Decays (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ K : Nat, 2 ≤ K ∧ 4 * rate r K ≤ t

theorem window_of_local (law : LocalLaws B E T r) (decay : Decays r) : Window B E := by
  intro t ht
  obtain ⟨K,hK,small⟩ := decay t ht
  refine ⟨K,hK,?_⟩
  intro d ls rs hl hr gl gr u v hu hv
  have h := replaceMiddle law d ls rs gl gr u v hu hv
  rw [hl,hr] at h
  exact le_trans h (by grind)

end LT

namespace LT

private theorem bernoulli {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (n : Nat) :
    (1 + (n:ℝ) * (1-r)) * rate r n ≤ 1 := by
  induction n with
  | zero => simp [rate]
  | succ n ih =>
    have hd : 0 ≤ 1-r := by grind
    have hsq := mul_nonneg (mul_nonneg (Nat.cast_nonneg (n+1)) hd) hd
    have h : (1 + ((n+1:Nat):ℝ) * (1-r))*r ≤ 1 + (n:ℝ)*(1-r) := by grind
    rw [rate, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right h (rate_nn hr n)) ih

private theorem upperNat (x : ℝ) : ∃ k : Nat, 2 ≤ k ∧ x ≤ (k:ℝ) := by
  exact ⟨⌈x⌉₊+2, by omega, (Nat.le_ceil x).trans (by gcongr; omega)⟩










theorem geometric {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) : Decays r := by
  intro t ht
  have hd : 0 < 1-r := by grind
  have hp := mul_pos ht hd
  obtain ⟨k, hk, hb⟩ := upperNat (4 / (t*(1-r)))
  refine ⟨k, hk, ?_⟩
  have h4 := mul_le_mul_of_nonneg_right hb (by grind : 0 ≤ t * (1-r))
  have h5 := div_mul_cancel₀ (4:ℝ) (show t*(1-r) ≠ 0 by grind)
  have h6 : 4 ≤ t * (1 + (k:ℝ)*(1-r)) := by grind
  have h7 := mul_le_mul_of_nonneg_right h6 (rate_nn hr k)
  have h8 := mul_le_mul_of_nonneg_left (bernoulli hr hu k) (by grind : 0 ≤ t)
  rw [mul_assoc] at h7
  rw [mul_one] at h8
  exact le_trans h7 h8

end LT

/-! ## Graph -/

/-!
  Pure support lemmas. A finite carrier is supplied by an exhaustive list,
  which may contain duplicates. No matrix, probability or tree axioms.
  For idempotent serial supports a recurrent vertex returns from every
  successor in one step. Its successor row is precisely its closed class.
-/
namespace LT.Graph

universe u
variable {Q : Type u}

abbrev Rel (Q : Type u) := Q → Q → Prop
def Serial (R : Rel Q) : Prop := ∀ i, ∃ j, R i j
def Transitive (R : Rel Q) : Prop :=
  ∀ ⦃i j k⦄, R i j → R j k → R i k
def Idempotent (R : Rel Q) : Prop :=
  ∀ i j, R i j ↔ ∃ k, R i k ∧ R k j
def Recurrent (R : Rel Q) (i : Q) : Prop := ∀ j, R i j → R j i
def Sharp (R : Rel Q) (i j : Q) : Prop := R i j ∧ Recurrent R j
def NoLeak (L E : Rel Q) : Prop :=
  ∀ ⦃i j⦄, Recurrent L i → Recurrent L j → E i j → L i j

/-- A nonempty closed class, using one-step connectivity of an
    idempotent relation. B is its membership predicate. -/
structure ClosedClass (R : Rel Q) (B : Q → Prop) : Prop where
  inhabited : ∃ i, B i
  closed : ∀ ⦃i j⦄, B i → R i j → B j
  connected : ∀ ⦃i j⦄, B i → B j → R i j

variable {R L E : Rel Q}

theorem Idempotent.transitive (h : Idempotent R) : Transitive R := by
  intro i j k hij hjk
  exact (h i k).mpr ⟨j, hij, hjk⟩

/-- If a successor a is not recurrent, moving past a to a state
    unable to return to a removes a from all further choices. -/
theorem reachIn (tot : Serial R) (tr : Transitive R) (xs : List Q) :
    ∀ i, (∀ j, R i j → j ∈ xs) → ∃ t, R i t ∧ Recurrent R t := by
  classical
  induction xs with
  | nil =>
    intro i cover
    obtain ⟨j, hij⟩ := tot i
    have bad := cover j hij
    simp at bad
  | cons a tail ih =>
    intro i cover
    by_cases hia : R i a
    · by_cases ha : Recurrent R a
      · exact ⟨a, hia, ha⟩
      · have exit : ∃ b, R a b ∧ ¬ R b a := by
          apply Classical.byContradiction
          intro none
          apply ha
          intro b hab
          exact Classical.byContradiction (fun hba => none ⟨b, hab, hba⟩)
        obtain ⟨b, hab, hn⟩ := exit
        have hib := tr hia hab
        have small : ∀ j, R b j → j ∈ tail := by
          intro j hbj
          rcases List.mem_cons.mp (cover j (tr hib hbj)) with heq | hmem
          · subst j
            exact False.elim (hn hbj)
          · exact hmem
        obtain ⟨t, hbt, ht⟩ := ih b small
        exact ⟨t, tr hib hbt, ht⟩
    · apply ih i
      intro j hij
      rcases List.mem_cons.mp (cover j hij) with heq | hmem
      · subst j
        exact False.elim (hia hij)
      · exact hmem

theorem reach (tot : Serial R) (tr : Transitive R)
    (xs : List Q) (allQ : ∀ i, i ∈ xs) (i : Q) :
    ∃ t, R i t ∧ Recurrent R t :=
  reachIn tot tr xs i (fun j _ => allQ j)

theorem rowClass (tot : Serial R) (tr : Transitive R)
    {i : Q} (hi : Recurrent R i) : ClosedClass R (R i) := by
  constructor
  · exact tot i
  · intro a b hia hab
    exact tr hia hab
  · intro a b hia hib
    exact tr (hi a hia) hib

/-- These are the local hypotheses actually used. In particular,
    only transitivity, not the reverse inclusion R ⊆ R², is needed. -/
structure Good (L E : Rel Q) : Prop where
  total : Serial L
  lowTrans : Transitive L
  highTrans : Transitive E
  incl : ∀ ⦃i j⦄, L i j → E i j
  noLeak : NoLeak L E

theorem ofIdempotent (tot : Serial L) (lo : Idempotent L)
    (hi : Idempotent E) (inc : ∀ ⦃i j⦄, L i j → E i j)
    (safe : NoLeak L E) : Good L E :=
  ⟨tot, lo.transitive, hi.transitive, inc, safe⟩

variable (g : Good L E) (xs : List Q) (allQ : ∀ i, i ∈ xs)
include g xs allQ

/-- FGKO (3.14), Boolean part. q need not be recurrent. -/
theorem returnLow {t q : Q} (ht : Recurrent L t) (htq : E t q) :
    L q t := by
  obtain ⟨r, hqr, hr⟩ := reach g.total g.lowTrans xs allQ q
  have htr := g.noLeak ht hr (g.highTrans htq (g.incl hqr))
  exact g.lowTrans hqr (ht r htr)

theorem sharpReturn {i t q : Q} (hit : Sharp L i t) (htq : E t q) :
    L q t :=
  returnLow g xs allQ hit.2 htq

theorem recurrentHigh {i : Q} (hi : Recurrent L i) : Recurrent E i := by
  intro j hij
  exact g.incl (returnLow g xs allQ hi hij)

theorem enterHigh (i : Q) : ∃ t, L i t ∧ Recurrent E t := by
  obtain ⟨t, hit, ht⟩ := reach g.total g.lowTrans xs allQ i
  exact ⟨t, hit, recurrentHigh g xs allQ ht⟩

theorem commonColumn {B : Q → Prop} (hb : ClosedClass E B) :
    ∃ t, B t ∧ Recurrent L t ∧ ∀ j, B j → L j t := by
  obtain ⟨i, hi⟩ := hb.inhabited
  obtain ⟨t, hit, ht⟩ := reach g.total g.lowTrans xs allQ i
  have bt := hb.closed hi (g.incl hit)
  exact ⟨t, bt, ht, fun j hj => returnLow g xs allQ ht (hb.connected bt hj)⟩

theorem rowColumn {i : Q} (hi : Recurrent E i) :
    ∃ t, E i t ∧ Recurrent L t ∧ ∀ j, E i j → L j t := by
  have tot : Serial E := by
    intro k
    obtain ⟨j, hkj⟩ := g.total k
    exact ⟨j, g.incl hkj⟩
  exact commonColumn g xs allQ (rowClass tot g.highTrans hi)

end LT.Graph

/-! ## Rows -/

/-! Finite row sums. The distinguished column is counted exactly once
for the guaranteed mass, even if the listing is not duplicate-free. -/
namespace LT
variable {Q : Type}

def mass (p : Q → ℝ) : List Q → ℝ
  | [] => 0
  | i::is => p i + mass p is

def mean (p f : Q → ℝ) : List Q → ℝ
  | [] => 0
  | i::is => p i * f i + mean p f is

theorem avgSub (p f g : Q → ℝ) (qs : List Q) :
    mean p (fun i => f i - g i) qs = mean p f qs - mean p g qs := by
  induction qs with
  | nil => rw [mean, mean, mean]; grind
  | cons i is ih =>
    rw [mean, mean, mean, ih]
    grind

theorem avgNeg (p f : Q → ℝ) (qs : List Q) :
    mean p (fun i => -f i) qs = - mean p f qs := by
  induction qs with
  | nil => rw [mean, mean]; grind
  | cons i is ih =>
    rw [mean, mean, ih]
    grind

theorem rowCeiling {p f : Q → ℝ} (qs : List Q) (nn : ∀ i, 0 ≤ p i)
    (b : ℝ) (hb : ∀ i, 0 < p i → f i ≤ b) :
    mean p f qs ≤ mass p qs * b := by
  induction qs with
  | nil => rw [mean,mass]; grind
  | cons i is ih =>
    rw [mean, mass, add_mul]
    have hi := nn i
    by_cases h : 0 < p i
    · have := mul_le_mul_of_nonneg_left (hb i h) hi
      grind
    · have hz : p i = 0 := by grind
      rw [hz]
      grind

theorem biasedCeiling {p f : Q → ℝ} (qs : List Q) (nn : ∀ i, 0 ≤ p i)
    (b : ℝ) (hb : ∀ i, 0 < p i → f i ≤ b) (t : Q) (mem : t ∈ qs)
    (δ : ℝ) (pos : 0 < δ) (heavy : δ ≤ p t) :
    mean p f qs ≤ δ * f t + (mass p qs - δ) * b := by
  induction qs with
  | nil => simp at mem
  | cons i is ih =>
    rw [mean, mass]
    rcases List.mem_cons.mp mem with eq|tail
    · subst i
      have h := mul_le_mul_of_nonneg_left (hb t (Std.lt_of_lt_of_le pos heavy))
        (show 0 ≤ p t - δ by grind)
      have k := rowCeiling is nn b hb
      grind
    · have k := ih tail
      have hi := nn i
      have h : p i * f i ≤ p i * b := by
        by_cases h : 0 < p i
        · exact mul_le_mul_of_nonneg_left (hb i h) hi
        · have hz : p i = 0 := by grind
          rw [hz]; grind
      grind

theorem peak (qs : List Q) (P : Q → Prop) (f : Q → ℝ) (i : Q) (hi : P i) :
    ∃ j, P j ∧ ∀ k ∈ qs, P k → f k ≤ f j := by
  induction qs with
  | nil => exact ⟨i,hi,by simp⟩
  | cons a xs ih =>
    obtain ⟨j,hj,high⟩ := ih
    by_cases h : P a ∧ f j ≤ f a
    · refine ⟨a,h.1,?_⟩
      intro k hk ok
      rcases List.mem_cons.mp hk with rfl|tail
      · exact le_rfl
      · exact le_trans (high k tail ok) h.2
    · refine ⟨j,hj,?_⟩
      intro k hk ok
      rcases List.mem_cons.mp hk with rfl|tail
      · grind
      · exact high k tail ok

theorem twoRows (qs : List Q) (full : ∀ i, i ∈ qs) (p q f g : Q → ℝ)
    (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i) (mp : mass p qs = 1) (mq : mass q qs = 1)
    (b : ℝ) (cross : ∀ i j, 0 < p i → 0 < q j → f i - g j ≤ b)
    (i j : Q) (ip : 0 < p i) (jq : 0 < q j) :
    mean p f qs - mean q g qs ≤ b := by
  obtain ⟨a,ha,ma⟩ := peak qs (fun x => 0 < p x) f i ip
  obtain ⟨c,hc,mc⟩ := peak qs (fun x => 0 < q x) (fun x => -g x) j jq
  have h1 := rowCeiling (f := f) qs np (f a) (fun k => ma k (full k))
  have h2 := rowCeiling (f := fun x => -g x) qs nq (-g c) (fun k => mc k (full k))
  rw [mp] at h1
  rw [mq, avgNeg] at h2
  have h3 := cross a c ha hc
  grind

theorem commonMass (qs : List Q) (full : ∀ i, i ∈ qs) (p q f : Q → ℝ)
    (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i) (mp : mass p qs = 1) (mq : mass q qs = 1)
    (b : ℝ) (cross : ∀ i j, 0 < p i → 0 < q j → f i - f j ≤ b)
    (δ : ℝ) (pos : 0 < δ) (cap : δ ≤ 1)
    (t : Q) (hp : δ ≤ p t) (hq : δ ≤ q t) :
    mean p f qs - mean q f qs ≤ (1-δ) * b := by
  obtain ⟨a,ha,ma⟩ := peak qs (fun x => 0 < p x) f t (Std.lt_of_lt_of_le pos hp)
  obtain ⟨c,hc,mc⟩ := peak qs (fun x => 0 < q x) (fun x => -f x) t (Std.lt_of_lt_of_le pos hq)
  have h1 := biasedCeiling (f := f) qs np (f a) (fun k => ma k (full k)) t (full t) δ pos hp
  have h2 := biasedCeiling (f := fun x => -f x) qs nq (-f c)
    (fun k => mc k (full k)) t (full t) δ pos hq
  rw [mp] at h1
  rw [mq, avgNeg] at h2
  have h3 := mul_le_mul_of_nonneg_left (cross a c ha hc) (show 0 ≤ 1 - δ by grind)
  grind

end LT

/-! ## Kernel -/

/-! Turning graph witnesses and explicit row entry bounds into local laws. -/
namespace LT
variable {A D Q F : Type}

/-- Local certificate for a finite transition family. The dual distance
can be implemented as maximum absolute row sum with all signed unit tests.
The gap uses the support of either the identity or the idempotent. -/
structure Certificate (B : Blocks A D) (E : Distance A) (T : Action A D F Q)
    (δ : ℝ) where
  qs : List Q
  full : ∀ i, i ∈ qs
  low : D → Graph.Rel Q
  high : D → Graph.Rel Q
  graph : ∀ d, Graph.Good (low d) (high d)
  shape : ∀ d i j, T.same d i j ↔ Graph.Recurrent (high d) i ∧ high d i j
  pos : 0 < δ
  cap : δ ≤ 1
  p : List A → Q → Q → ℝ
  nn : ∀ w i j, 0 ≤ p w i j
  unitMass : ∀ w i, mass (p w i) qs = 1
  evalRow : ∀ w f i, T.val (T.act w f) i = mean (p w i) (T.val f) qs
  dual : ∀ x y b, E.dist x y ≤ b ↔ ∀ f, Everywhere T (T.act x f) (T.act y f) b
  lower : ∀ d x, B.good d x → ∀ i j, low d i j → δ ≤ p x i j
  middle : ∀ d w, B.gap d w ↔ (∀ i j, 0 < p w i j ↔ high d i j) ∨
    (∀ i j, 0 < p w i j ↔ i = j)
  next : ∀ w a i j, 0 < p (w ++ [a]) i j ↔ ∃ k, 0 < p w i k ∧ 0 < p [a] k j

namespace Certificate
variable {B : Blocks A D} {E : Distance A} {T : Action A D F Q} {δ : ℝ}
variable (C : Certificate B E T δ)

theorem highSelf (d : D) (i : Q) (hi : Graph.Recurrent (C.high d) i) :
    C.high d i i := by
  obtain ⟨j,hj⟩ := (C.graph d).total i
  have h := (C.graph d).incl hj
  exact (C.graph d).highTrans h (hi j h)

theorem linked (d : D) (i j k : Q) (hi : Graph.Recurrent (C.high d) i)
    (hj : C.high d i j) (hk : C.high d i k) : T.same d j k := by
  have tr := (C.graph d).highTrans
  apply (C.shape d j k).mpr
  exact ⟨fun l h => tr (hi l (tr hj h)) hj, tr (hi j hj) hk⟩

theorem inClass (d : D) (w : List A) (hw : B.gap d w)
    (i j k : Q) (hj : C.high d i j) (hk : 0 < C.p w j k) : C.high d i k := by
  rcases (C.middle d w).mp hw with h|h
  · exact (C.graph d).highTrans hj ((h j k).mp hk)
  · rwa [← (h j k).mp hk]

theorem hasTarget (w : List A) (i : Q) : ∃ j, 0 < C.p w i j := by
  apply Classical.byContradiction
  intro h
  have z : ∀ j, C.p w i j = 0 := by
    intro j
    have h1 := C.nn w i j
    have h2 : ¬ 0 < C.p w i j := fun hp => h ⟨j,hp⟩
    grind
  have zz : ∀ xs, mass (C.p w i) xs = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons j js ih => rw [mass,z,ih]; grind
  have h3 := zz C.qs
  rw [C.unitMass] at h3
  exact (by norm_num : (1 : ℝ) ≠ 0) h3

theorem singleGap {d : D} {x : List A} (g : B.good d x) : B.gap d x := by
  have h := B.intoGap d [x] (by simp) (by simpa using g)
  simpa using h

include C in
theorem localOfRows : LocalLaws B E T (1-δ) := by
  have cap := C.cap
  refine ⟨by grind, fun x y b => (C.dual x y b).mpr, ?_, ?_, ?_, ?_⟩
  · intro d x good f b _ osc i j hij
    obtain ⟨hi,ij⟩ := (C.shape d i j).mp hij
    have ii := C.highSelf d i hi
    obtain ⟨t,_,_,col⟩ := Graph.rowColumn (C.graph d) C.qs C.full hi
    rw [C.evalRow,C.evalRow]
    apply commonMass C.qs C.full _ _ _ (C.nn x i) (C.nn x j)
      (C.unitMass x i) (C.unitMass x j) b _ δ C.pos C.cap t
      (C.lower d x good i t (col i ii)) (C.lower d x good j t (col j ij))
    intro a c ha hc
    exact osc a c (C.linked d i a c hi
      (C.inClass d x (singleGap good) i i a ii ha)
      (C.inClass d x (singleGap good) i j c ij hc))
  · intro d u v hu hv f b osc i hi
    obtain ⟨ri,ii⟩ := (C.shape d i i).mp hi
    obtain ⟨a,ha⟩ := C.hasTarget u i
    obtain ⟨c,hc⟩ := C.hasTarget v i
    rw [C.evalRow,C.evalRow]
    apply twoRows C.qs C.full _ _ _ _ (C.nn u i) (C.nn v i)
      (C.unitMass u i) (C.unitMass v i) b _ a c ha hc
    intro j k hj hk
    exact osc j k (C.linked d i j k ri
      (C.inClass d u hu i i j ii hj) (C.inClass d v hv i i k ii hk))
  · intro d x good f g b closed i hi
    obtain ⟨ri,ii⟩ := (C.shape d i i).mp hi
    rw [C.evalRow,C.evalRow,← avgSub]
    have h : ∀ j, 0 < C.p x i j → T.val f j - T.val g j ≤ b := by
      intro j hj
      have ij := C.inClass d x (singleGap good) i i j ii hj
      exact closed j (C.linked d i j j ri ij ij)
    have h' := rowCeiling (f := fun j => T.val f j - T.val g j) C.qs (C.nn x i) b h
    rw [C.unitMass, one_mul] at h'
    exact h'
  · intro d x good f g b c _ closed every i
    obtain ⟨t,ht,rt⟩ := Graph.enterHigh (C.graph d) C.qs C.full i
    have st := (C.shape d t t).mpr ⟨rt,C.highSelf d t rt⟩
    have cm := mul_le_mul_of_nonneg_left (closed t st) (le_of_lt C.pos)
    have h := biasedCeiling (f := fun j => T.val f j - T.val g j) C.qs
      (C.nn x i) (b+c) (fun j _ => every j) t (C.full t) δ C.pos
      (C.lower d x good i t ht)
    rw [C.unitMass, avgSub] at h
    rw [C.evalRow,C.evalRow]
    grind

end Certificate
end LT

/-! ## Conclusion -/

/-! End-to-end statements conditional on the specified certificates. -/
namespace LT
variable {A Q F D : Type} {B : Blocks A D} {E : Distance A}
variable {T : Action A D F Q} {δ : ℝ}

namespace Certificate
variable (C : Certificate B E T δ)

include C in
theorem gapRecognized (d : D) : Recognized (B.gap d) := by
  let S := fun (w : List A) (i j : Q) => 0 < C.p w i j
  let accept := fun e : Q → Q → Prop =>
    (∀ i j, e i j ↔ C.high d i j) ∨ (∀ i j, e i j ↔ i = j)
  have heq : B.gap d = (fun w => accept (S w)) :=
    funext fun w => propext (C.middle d w)
  rw [heq]
  exact recognizeSupport C.qs C.full S C.next accept

include C in
theorem uniform (height : ∃ h, ∀ w, Tree B h w) (decay : Decays (1-δ)) :
    Uniform E :=
  uniform_of_tree C.gapRecognized (window_of_local C.localOfRows decay) height

include C in
theorem readBound (f : F) (i : Q) (x y : List A) :
    T.val (T.act x f) i - T.val (T.act y f) i ≤ E.dist x y :=
  (C.dual x y _).mp le_rfl f i

/-- f can be any event's indicator. In particular equality at either
endpoint has the required inclusion/exclusion behaviour. -/
theorem separator (height : ∃ h, ∀ w, Tree B h w) (decay : Decays (1-δ))
    (f : F) (i : Q) (x y : ℝ) (hy : 0 < y) :
    Separates (fun w => mean (C.p w i) (T.val f) C.qs) x y := by
  apply threshold (C.uniform height decay) _ _ x y hy
  intro a b
  have h := C.readBound f i a b
  rw [C.evalRow,C.evalRow] at h
  exact h

theorem singletonMean (qs : List Q) (nodup : qs.Nodup) (p g : Q → ℝ) (j : Q)
    (yes : g j = 1) (no : ∀ k, k ≠ j → g k = 0) :
    (j ∈ qs → mean p g qs = p j) ∧ (j ∉ qs → mean p g qs = 0) := by
  induction qs with
  | nil => simp [mean]
  | cons i xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nodup
    obtain ⟨hit,miss⟩ := ih nd
    by_cases eq : i = j
    · subst i
      rw [mean, yes, miss out, mul_one, add_zero]
      simp
    · rw [mean, no i eq, mul_zero, zero_add]
      simpa [List.mem_cons,Ne.symm eq] using And.intro hit miss

/-- One finite deterministic state machine, with an entire matrix of
real outputs at each state, uniform in the input word and both indices. -/
theorem matrixDFA (height : ∃ h, ∀ w, Tree B h w) (decay : Decays (1-δ))
    (nd : C.qs.Nodup) (ind : Q → F)
    (yes : ∀ j, T.val (ind j) j = 1) (no : ∀ j k, k ≠ j → T.val (ind j) k = 0)
    (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ out : M.Q → Q → Q → ℝ, ∀ w i j,
      C.p w i j - t < out (M.run w) i j ∧ out (M.run w) i j < C.p w i j + t := by
  have read (w : List A) (i j : Q) : T.val (T.act w (ind j)) i = C.p w i j := by
    rw [C.evalRow]
    exact (singletonMean C.qs nd _ _ j (yes j) (no j)).1 (C.full j)
  let f := fun w (ij : Q × Q) => C.p w ij.1 ij.2
  have lip : ∀ a b ij, f a ij - f b ij ≤ E.dist a b := by
    rintro a b ⟨i,j⟩
    have h := C.readBound (ind j) i a b
    rw [read,read] at h
    exact h
  obtain ⟨M,out,bound⟩ := simultaneous (C.uniform height decay) f lip t ht
  exact ⟨M,fun s i j => out s (i,j),fun w i j => bound w (i,j)⟩

end Certificate
end LT

/-! ## Lower -/

/-! Local bound for every legally labelled tree of bounded height.
    Rows and Graph must precede this section. -/
namespace LT.Lower
open LT.Graph
variable {A Q : Type}

abbrev Table (A Q : Type) := List A → Q → Q → ℝ

structure Law (p : Table A Q) (qs : List Q) (d : ℝ) : Prop where
  full : ∀ q, q ∈ qs
  nn : ∀ w i j, 0 ≤ p w i j
  unitMass : ∀ w i, mass (p w i) qs = 1
  prod : ∀ x y i j, p (x ++ y) i j = mean (p x i) (fun k => p y k j) qs
  pos : 0 < d
  small : d ≤ 1
  leaf : ∀ w, w.length ≤ 1 → ∀ i j, 0 < p w i j → d ≤ p w i j

def supp (p : Table A Q) (w : List A) : Rel Q := fun i j => 0 < p w i j
def Exact (p : Table A Q) (w : List A) (e : Rel Q) :=
  ∀ i j, e i j ↔ 0 < p w i j
def comp (l r : Rel Q) : Rel Q := fun i j => ∃ k, l i k ∧ r k j

variable {p : Table A Q} {qs : List Q} {d : ℝ}
variable (law : Law p qs d)
include law

theorem onePath (x y : List A) (i k j : Q) :
    p x i k * p y k j ≤ p (x ++ y) i j := by
  by_cases h : 0 < p x i k
  · have aux := biasedCeiling (p := p x i) (f := fun r => -p y r j)
      qs (law.nn x i) 0 (by
        intro r _
        have := law.nn y r j
        grind) k (law.full k) (p x i k) h le_rfl
    rw [avgNeg] at aux
    rw [law.prod]
    grind
  · have hh := law.nn x i k
    have hz : p x i k = 0 := by grind
    rw [hz, zero_mul]
    exact law.nn _ _ _

theorem wholeRow (x y : List A) (i j : Q) (b : ℝ)
    (good : ∀ k, 0 < p x i k → b ≤ p y k j) :
    b ≤ p (x ++ y) i j := by
  have aux := rowCeiling (p := p x i) (f := fun k => -p y k j)
    qs (law.nn x i) (-b) (by
      intro k hk
      have := good k hk
      grind)
  rw [law.unitMass, avgNeg] at aux
  rw [law.prod]
  grind

theorem exactProd {x y : List A} {l r : Rel Q}
    (hx : Exact p x l) (hy : Exact p y r) :
    Exact p (x ++ y) (comp l r) := by
  intro i j
  constructor
  · rintro ⟨k, h, g⟩
    exact Std.lt_of_lt_of_le (mul_pos ((hx i k).mp h) ((hy k j).mp g))
      (onePath law x y i k j)
  · intro h
    apply Classical.byContradiction
    intro bad
    have aux := rowCeiling (p := p x i) (f := fun k => p y k j)
      qs (law.nn x i) 0 (by
        intro k hk
        by_cases hk' : 0 < p y k j
        · exact False.elim (bad ⟨k,(hx i k).mpr hk,(hy k j).mpr hk'⟩)
        · grind)
    rw [law.prod] at h
    grind

theorem exactTwice {x y : List A} {e : Rel Q} (idem : Idempotent e)
    (hx : Exact p x e) (hy : Exact p y e) : Exact p (x ++ y) e := by
  intro i j
  exact (idem i j).trans (exactProd law hx hy i j)

theorem exactMany {e : Rel Q} (idem : Idempotent e) (xs : List (List A))
    (ne : xs ≠ []) (allX : ∀ w, w ∈ xs → Exact p w e) :
    Exact p xs.flatten e := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    have hx := allX x (by simp)
    rw [List.flatten_cons]
    by_cases h : xs = []
    · subst xs
      simpa using hx
    · exact exactTwice law idem hx (ih h (fun w hw => allX w (by simp [hw])))

omit law

def floorAt (d : ℝ) (h : Nat) := d ^ (2^h : Nat)

theorem powPlus (d : ℝ) (m n : Nat) : d ^ (m+n) = d ^ m * d ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ d n, mul_assoc]

theorem squareStep (d : ℝ) (h : Nat) :
    floorAt d (h+1) = floorAt d h * floorAt d h := by
  unfold floorAt
  rw [Nat.pow_succ, Nat.mul_two, powPlus]

theorem bounds (hd : 0 < d) (cap : d ≤ 1) (h : Nat) :
    0 < floorAt d h ∧ floorAt d h ≤ d := by
  induction h with
  | zero => simpa [floorAt, pow_one] using (And.intro hd (le_refl d))
  | succ h ih =>
    rw [squareStep]
    have t := mul_le_mul_of_nonneg_left (le_trans ih.2 cap) (le_of_lt ih.1)
    rw [mul_one] at t
    exact ⟨mul_pos ih.1 ih.1, le_trans t ih.2⟩

theorem productFloor {b r s : ℝ} (hb : 0 < b) (hr : b ≤ r) (hs : b ≤ s) :
    b * b ≤ r * s :=
  le_trans (mul_le_mul_of_nonneg_right hr (le_of_lt hb))
    (mul_le_mul_of_nonneg_left hs (le_trans (le_of_lt hb) hr))

/-- h is a height bound, not necessarily the exact height. Wide nodes
    have two end children and a nonempty list of middle children. -/
inductive Tree (P : Table A Q) : Nat → List A → Rel Q → Rel Q → Prop where
  | leaf (h : Nat) (w : List A) (short : w.length ≤ 1) :
      Tree P h w (supp P w) (supp P w)
  | binary {h : Nat} {x y : List A} {l e r f : Rel Q} :
      Tree P h x l e → Tree P h y r f →
      Tree P (h+1) (x ++ y) (comp l r) (comp e f)
  | wide {h : Nat} {x y : List A} {mid : List (List A)} {l e : Rel Q} :
      Good l e → Idempotent l → Idempotent e →
      Tree P h x l e → Tree P h y l e →
      mid ≠ [] → (∀ z, z ∈ mid → Tree P h z l e) →
      Tree P (h+1) (x ++ (mid.flatten ++ y)) (Sharp l) e

include law

theorem lowerBound {h : Nat} {w : List A} {l e : Rel Q}
    (tree : Tree p h w l e) :
    Exact p w e ∧ ∀ i j, l i j → floorAt d h ≤ p w i j := by
  induction tree with
  | leaf h w short =>
    refine ⟨fun _ _ => Iff.rfl, ?_⟩
    intro i j hi
    exact le_trans (bounds law.pos law.small h).2 (law.leaf w short i j hi)
  | @binary h x y l e r f _ _ ix iy =>
    refine ⟨exactProd law ix.1 iy.1, ?_⟩
    intro i j hij
    obtain ⟨k,hik,hkj⟩ := hij
    rw [squareStep]
    exact le_trans
      (productFloor (bounds law.pos law.small h).1 (ix.2 i k hik) (iy.2 k j hkj))
      (onePath law x y i k j)
  | @wide h x y mid l e g _ ie _ _ ne _ ix iy im =>
    have em : Exact p mid.flatten e := exactMany law ie mid ne
      (fun z hz => (im z hz).1)
    refine ⟨exactTwice law ie ix.1 (exactTwice law ie em iy.1), ?_⟩
    intro i t hit
    have last : floorAt d h ≤ p (mid.flatten ++ y) t t := by
      apply wholeRow law
      intro q hq
      have hqt := sharpReturn g qs law.full hit ((em t q).mpr hq)
      exact iy.2 q t hqt
    rw [squareStep]
    exact le_trans
      (productFloor (bounds law.pos law.small h).1 (ix.2 i t hit.1) last)
      (onePath law x (mid.flatten ++ y) i t t)

end LT.Lower

/-! ## Dual -/

/-! The largest one-sided discrepancy over all [0,1]-valued tests is
attained by a Boolean test on the positive part of one row difference. -/
namespace LT

abbrev Test (Q : Type) := {f : Q → ℝ // ∀ i, 0 ≤ f i ∧ f i ≤ 1}

private theorem bestTest {Q : Type} (qs : List Q) (r s : Q → ℝ) :
    ∃ g : Test Q, ∀ f : Test Q,
      mean r f.val qs - mean s f.val qs ≤ mean r g.val qs - mean s g.val qs := by
  let g : Q → ℝ := fun i => if s i < r i then 1 else 0
  have hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
    intro i
    unfold g
    split <;> grind
  refine ⟨⟨g,hg⟩,?_⟩
  intro f
  change mean r f.val qs - mean s f.val qs ≤ mean r g qs - mean s g qs
  induction qs with
  | nil => exact le_rfl
  | cons i is ih =>
    have hi : r i * f.val i - s i * f.val i ≤ r i * g i - s i * g i := by
      by_cases h : s i < r i
      · have eq : g i = 1 := ite_eq_left h
        rw [eq]
        have upper := mul_le_mul_of_nonneg_left (f.property i).2
          (show 0 ≤ r i - s i by grind)
        grind
      · have eq : g i = 0 := ite_eq_right h
        rw [eq]
        have lower := mul_le_mul_of_nonneg_left (f.property i).1
          (show 0 ≤ s i - r i by grind)
        grind
    rw [mean,mean,mean,mean]
    grind

theorem buildDual {A Q : Type} (qs : List Q) (full : ∀ i, i ∈ qs)
    (i0 : Q) (p : List A → Q → Q → ℝ) :
    ∃ d : List A → List A → ℝ, ∀ x y b, d x y ≤ b ↔
      ∀ (f : Test Q) (i : Q), mean (p x i) f.val qs - mean (p y i) f.val qs ≤ b := by
  classical
  have point (x y : List A) : ∃ z : ℝ, ∀ b, z ≤ b ↔
      ∀ (f : Test Q) (i : Q), mean (p x i) f.val qs - mean (p y i) f.val qs ≤ b := by
    let g := fun i => Classical.choose (bestTest qs (p x i) (p y i))
    let score := fun i => mean (p x i) (g i).val qs - mean (p y i) (g i).val qs
    obtain ⟨j,_,high⟩ := peak qs (fun _ => True) score i0 trivial
    refine ⟨score j, ?_⟩
    intro b
    constructor
    · intro h f i
      have best := Classical.choose_spec (bestTest qs (p x i) (p y i)) f
      exact le_trans best (le_trans (high i (full i) trivial) h)
    · intro h
      exact h (g j) j
  exact ⟨fun x y => Classical.choose (point x y),
    fun x y => Classical.choose_spec (point x y)⟩

end LT

/-! ## Forest -/

namespace LT
open Graph
variable {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

abbrev Tag (Q : Type) := {z : Rel Q × Rel Q // Good z.1 z.2 ∧ Idempotent z.2}

theorem listTags (qs : List Q) (full : ∀ i, i ∈ qs) :
    ∃ ds : List (Tag Q), ∀ z, z ∈ ds := by
  classical
  have hq : Determinization.Listed Q := ⟨qs,full⟩
  obtain ⟨pairs,pa⟩ := Determinization.listedProd hq hq
  obtain ⟨fs,hfs⟩ := Determinization.onPoints pairs
  have hr : Determinization.Listed (Rel Q) := by
    refine ⟨fs.map (fun f i j => f (i,j)),?_⟩
    intro R
    obtain ⟨f,hf,e⟩ := hfs (fun ij => R ij.1 ij.2)
    exact List.mem_map.mpr ⟨f,hf,funext fun i => funext fun j =>
      propext (e (i,j) (pa (i,j)))⟩
  obtain ⟨zs,hzs⟩ := Determinization.listedProd hr hr
  let get : (Rel Q × Rel Q) → List (Tag Q) := fun z =>
    if h : Good z.1 z.2 ∧ Idempotent z.2 then [⟨z,h⟩] else []
  refine ⟨zs.flatMap get,?_⟩
  rintro ⟨z,h⟩
  refine List.mem_flatMap.mpr ⟨z,hzs z,?_⟩
  simp [get,h]

theorem makeBlocks (law : Lower.Law p qs d) (alphabet : List A)
    (fin : ∀ a, a ∈ alphabet) (H : Nat) :
    ∃ B : Blocks A (Tag Q),
      (∀ z w, B.good z w ↔ Lower.Exact p w z.val.2 ∧
        ∀ i j, z.val.1 i j → Lower.floorAt d H ≤ p w i j) ∧
      (∀ z w, B.gap z w ↔ (∀ i j, 0 < p w i j ↔ z.val.2 i j) ∨
        (∀ i j, 0 < p w i j ↔ i = j)) := by
  obtain ⟨ds,allD⟩ := listTags qs law.full
  let child := fun (z : Tag Q) (w : List A) =>
    Lower.Exact p w z.val.2 ∧ ∀ i j, z.val.1 i j → Lower.floorAt d H ≤ p w i j
  let gap := fun (z : Tag Q) (w : List A) =>
    (∀ i j, 0 < p w i j ↔ z.val.2 i j) ∨ (∀ i j, 0 < p w i j ↔ i = j)
  have hg : ∀ z (xs : List (List A)), xs ≠ [] →
      (∀ x ∈ xs, child z x) → gap z xs.flatten := by
    intro z xs ne kids
    have h := Lower.exactMany law z.property.2 xs ne (fun x hx => (kids x hx).1)
    exact .inl (fun i j => (h i j).symm)
  exact ⟨⟨alphabet,fin,ds,allD,child,gap,hg⟩,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem floorAnti (hd : 0 < d) (hc : d ≤ 1) (m n : Nat) (h : m ≤ n) :
    Lower.floorAt d n ≤ Lower.floorAt d m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact le_rfl
  | succ n ih =>
    by_cases eq : m = n+1
    · subst m
      exact le_rfl
    obtain ⟨pos,cap⟩ := Lower.bounds hd hc n
    have hh := mul_le_mul_of_nonneg_left (le_trans cap hc) (le_of_lt pos)
    rw [mul_one] at hh
    rw [Lower.squareStep]
    exact le_trans hh (ih (by omega))

/-- The only words needing a good lower label are children of a wide
node. They have genuine derivations. Overlaps never require relabelling. -/
theorem eraseTree (law : Lower.Law p qs d) (H : Nat) (B : Blocks A (Tag Q))
    (good : ∀ z w, B.good z w ↔ Lower.Exact p w z.val.2 ∧
        ∀ i j, z.val.1 i j → Lower.floorAt d H ≤ p w i j)
    {h : Nat} {w : List A} {l e : Rel Q} (tr : Lower.Tree p h w l e) (le : h ≤ H) :
    Tree B h w := by
  induction tr with
  | leaf h w short =>
    have hw : w = [] ∨ ∃ a, w = [a] := by
      cases w with
      | nil => exact .inl rfl
      | cons a v =>
        have e : v = [] := List.length_eq_zero_iff.mp (by simpa using short)
        exact .inr ⟨a,by rw [e]⟩
    cases h with
    | zero => exact hw
    | succ n => exact .inl hw
  | @binary h x y l e s f _ _ ix iy =>
    have ht : h ≤ H := by omega
    exact .inr (.inl ⟨x,y,ix ht,iy ht,rfl⟩)
  | @wide h x y mid l e g _ ie tx ty ne tm ix iy im =>
    have ht : h ≤ H := by omega
    let z : Tag Q := ⟨(l,e),g,ie⟩
    have child (v : List A) (hv : Lower.Tree p h v l e) : B.good z v := by
      obtain ⟨exactV,lo⟩ := Lower.lowerBound law hv
      exact (good z v).mpr ⟨exactV,fun i j hij =>
        le_trans (floorAnti law.pos law.small h H ht) (lo i j hij)⟩
    refine .inr (.inr ⟨z,x :: (mid ++ [y]),?_,?_,?_⟩)
    · have hp : mid.length ≠ 0 := fun hz => ne (List.length_eq_zero_iff.mp hz)
      rw [List.length_cons,List.length_append,List.length_singleton]
      omega
    · refine List.forall_mem_cons.mpr ⟨⟨child x tx,ix ht⟩,List.forall_mem_append.mpr
        ⟨fun v hv => ⟨child v (tm v hv), im v hv ht⟩,?_⟩⟩
      intro v hv
      rw [List.mem_singleton.mp hv]
      exact ⟨child y ty,iy ht⟩
    · simp [List.flatten_append]

def Forest (p : Lower.Table A Q) : Prop :=
  ∃ H : Nat, ∀ w, ∃ l e, Lower.Tree p H w l e

end LT

/-! ## Model -/

/-! Building the action on tests and its subadditive distance directly
from real stochastic rows. No product law for expectations is assumed. -/
namespace LT

private theorem rowLinear {Q : Type} (c : ℝ) (r s f : Q → ℝ) (js : List Q) :
    mean (fun j => c * r j + s j) f js = c * mean r f js + mean s f js := by
  induction js with
  | nil => simp only [mean]; grind
  | cons j js ih =>
    simp only [mean,ih]
    grind

private theorem rowsSwap {Q : Type} (r : Q → ℝ) (s : Q → Q → ℝ) (f : Q → ℝ)
    (is js : List Q) :
    mean (fun j => mean r (fun i => s i j) is) f js =
    mean r (fun i => mean (s i) f js) is := by
  induction is with
  | nil =>
    simp only [mean]
    induction js with
    | nil => rfl
    | cons j js ih => rw [mean,ih]; grind
  | cons i is ih =>
    simp only [mean]
    rw [rowLinear,ih]

theorem makeModel {A Q D : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}
    (law : Lower.Law p qs d) (i0 : Q)
    (unit : ∀ (f : Q → ℝ) i, mean (p [] i) f qs = f i)
    (same : D → Q → Q → Prop) :
    ∃ (E : Distance A) (T : Action A D (Test Q) Q),
      T.val = (fun f => f.val) ∧ T.same = same ∧
      (∀ w f i, T.val (T.act w f) i = mean (p w i) (T.val f) qs) ∧
      ∀ x y b, E.dist x y ≤ b ↔ ∀ f, Everywhere T (T.act x f) (T.act y f) b := by
  have assoc (x y : List A) (i : Q) (f : Q → ℝ) :
      mean (p (x ++ y) i) f qs = mean (p x i) (fun k => mean (p y k) f qs) qs := by
    have e : p (x ++ y) i = (fun j => mean (p x i) (fun k => p y k j) qs) :=
      funext (law.prod x y i)
    rw [e]
    exact rowsSwap (p x i) (p y) f qs qs
  have bounded (w : List A) (f : Test Q) (i : Q) :
      0 ≤ mean (p w i) f.val qs ∧ mean (p w i) f.val qs ≤ 1 := by
    have hi := rowCeiling (f := f.val) qs (law.nn w i) 1 (fun j _ => (f.property j).2)
    have lo := rowCeiling (f := fun j => -f.val j) qs (law.nn w i) 0 (by
      intro j _
      have hj := (f.property j).1
      grind)
    rw [law.unitMass] at hi
    rw [avgNeg,law.unitMass] at lo
    grind
  let act : List A → Test Q → Test Q := fun w f =>
    ⟨fun i => mean (p w i) f.val qs,bounded w f⟩
  let T : Action A D (Test Q) Q := {
    act := act
    val := fun f => f.val
    same := same
    nilAct := fun f => Subtype.ext (funext (unit f.val))
    catAct := fun x y f => Subtype.ext (funext fun i => assoc x y i f.val)
    span := by
      intro f g i j
      have hf := (f.property i).2
      have hg := (g.property j).1
      change f.val i - g.val j ≤ 2
      grind
  }
  obtain ⟨dist,dual⟩ := buildDual qs law.full i0 p
  have ctrl (x y : List A) (f : Test Q) (i : Q) :
      mean (p x i) f.val qs - mean (p y i) f.val qs ≤ dist x y :=
    (dual x y _).mp le_rfl f i
  have dz (x : List A) : dist x x = 0 := by
    apply le_antisymm
    · apply (dual x x 0).mpr
      intro f i
      grind
    · have h := ctrl x x ⟨fun _ => 0,by intro i; grind⟩ i0
      grind
  have tri (x y z : List A) : dist x z ≤ dist x y + dist y z := by
    apply (dual x z _).mpr
    intro f i
    have hx := ctrl x y f i
    have hy := ctrl y z f i
    grind
  have app (x y u v : List A) : dist (x ++ y) (u ++ v) ≤ dist x u + dist y v := by
    apply (dual _ _ _).mpr
    intro f i
    rw [assoc,assoc]
    have h1 := ctrl x u (act y f) i
    change mean (p x i) (fun j => mean (p y j) f.val qs) qs -
      mean (p u i) (fun j => mean (p y j) f.val qs) qs ≤ dist x u at h1
    have h2 := rowCeiling
      (f := fun j => mean (p y j) f.val qs - mean (p v j) f.val qs)
      qs (law.nn u i) (dist y v) (fun j _ => ctrl y v f j)
    rw [law.unitMass,one_mul] at h2
    rw [avgSub (p u i) (fun j => mean (p y j) f.val qs)
      (fun j => mean (p v j) f.val qs) qs] at h2
    grind
  exact ⟨⟨dist,dz,tri,app⟩,T,rfl,rfl,fun _ _ _ => rfl,dual⟩

end LT

/-! ## Main -/

namespace LT
variable {A Q : Type}

/-- A finite real stochastic word morphism. Unit is written in its action
on arbitrary columns. d only concerns leaf words (length zero or one). -/
structure System (p : Lower.Table A Q) (qs : List Q) (d : ℝ) extends
    Lower.Law p qs d where
  nodup : qs.Nodup
  start : Q
  unit : ∀ (f : Q → ℝ) i, mean (p [] i) f qs = f i
  alphabet : List A
  finiteAlphabet : ∀ a, a ∈ alphabet

variable {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

theorem fromForest (s : System p qs d) (forest : Forest p) :
    ∃ E : Distance A, Uniform E ∧
      ∀ x y (f : Test Q) i, mean (p x i) f.val qs - mean (p y i) f.val qs ≤ E.dist x y := by
  obtain ⟨H,hH⟩ := forest
  let law := s.toLaw
  let δ := Lower.floorAt d H
  obtain ⟨pos,small⟩ := Lower.bounds law.pos law.small H
  have cap : δ ≤ 1 := le_trans small law.small
  obtain ⟨B,good,gap⟩ := makeBlocks law s.alphabet s.finiteAlphabet H
  let same := fun (z : Tag Q) (i j : Q) =>
    Graph.Recurrent z.val.2 i ∧ z.val.2 i j
  obtain ⟨E,T,valEq,relEq,evalRow,dual⟩ := makeModel law s.start s.unit same
  have forest' : ∃ h, ∀ w, Tree B h w := by
    refine ⟨H,?_⟩
    intro w
    obtain ⟨l,e,tree⟩ := hH w
    exact eraseTree law H B good tree (Nat.le_refl H)
  have hdec : Decays (1-δ) := by
    have hpos : 0 < δ := pos
    exact geometric (by grind) (by grind)
  let C : Certificate B E T δ := {
    qs := qs
    full := law.full
    low := fun z => z.val.1
    high := fun z => z.val.2
    graph := fun z => z.property.1
    shape := by
      intro z i j
      rw [relEq]
    pos := pos
    cap := cap
    p := p
    nn := law.nn
    unitMass := law.unitMass
    evalRow := evalRow
    dual := dual
    lower := fun z x ok => ((good z x).mp ok).2
    middle := gap
    next := by
      intro w a i j
      have ez (v : List A) : Lower.Exact p v (Lower.supp p v) := fun _ _ => Iff.rfl
      exact (Lower.exactProd law (ez w) (ez [a]) i j).symm
  }
  refine ⟨E,C.uniform forest' hdec,?_⟩
  intro x y f i
  have h := C.readBound f i x y
  rw [evalRow,evalRow,valEq] at h
  exact h

/-- The same finite state and the same representative word work
simultaneously for all starting states and [0,1]-valued real tests. -/
theorem uniformTests (s : System p qs d) (forest : Forest p) (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ rep : M.Q → List A,
      (∀ w, M.run (rep (M.run w)) = M.run w) ∧
      ∀ w i (f : Test Q),
        mean (p w i) f.val qs - t < mean (p (rep (M.run w)) i) f.val qs ∧
        mean (p (rep (M.run w)) i) f.val qs < mean (p w i) f.val qs + t := by
  obtain ⟨E,unif,bound⟩ := fromForest s forest
  obtain ⟨M,rep,hr,near⟩ := unif t ht
  refine ⟨M,rep,hr,?_⟩
  intro w i f
  have h := near w
  have left := bound w (rep (M.run w)) f i
  have right := bound (rep (M.run w)) w f i
  grind

/-- Main matrix statement. The representative is a genuine word. -/
theorem matrixApprox (s : System p qs d) (forest : Forest p) (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ rep : M.Q → List A,
      (∀ w, M.run (rep (M.run w)) = M.run w) ∧
      ∀ w i j, p w i j - t < p (rep (M.run w)) i j ∧
        p (rep (M.run w)) i j < p w i j + t := by
  classical
  obtain ⟨M,rep,hr,close⟩ := uniformTests s forest t ht
  refine ⟨M,rep,hr,?_⟩
  intro w i j
  let f : Test Q := ⟨fun k => if k = j then 1 else 0, by intro k; dsimp only; split <;> grind⟩
  have h (v : List A) : mean (p v i) f.val qs = p v i j :=
    (Certificate.singletonMean qs s.nodup (p v i) f.val j
      (by simp [f]) (by intro k ne; simp [f,ne])).1 (s.full j)
  have z := close w i f
  rw [h,h] at z
  exact z

noncomputable def indicator (S : Q → Prop) : Test Q := by
  classical
  exact ⟨fun k => if S k then 1 else 0, by intro k; dsimp only; split <;> grind⟩

/-- CSL 2018, Def. 6 and the universal quantifiers in Def. 10, on real
thresholds. No isolation promise or uniqueness of parse is required. -/
theorem regularApprox (s : System p qs d) (forest : Forest p) (i : Q)
    (accept : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    Separates (fun w => mean (p w i) (indicator accept).val qs) x y := by
  obtain ⟨E,unif,bound⟩ := fromForest s forest
  exact threshold unif _ (fun a b => bound a b (indicator accept) i) x y hy

end LT
/-! ## The intermediate factorization condition and the leaktight hypothesis

RawTree has *no* no-leak premise. Its uniform existence is precisely the
factorization property proved below. Generated is the least inductive
closure of letter / unit pairs under product and idempotent stabilization.
-/
namespace LT
open Graph
variable {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

inductive Generated (p : Lower.Table A Q) : Rel Q → Rel Q → Prop where
  | gen (w : List A) (h : w.length ≤ 1) :
      Generated p (Lower.supp p w) (Lower.supp p w)
  | mul {l e r f : Rel Q} : Generated p l e → Generated p r f →
      Generated p (Lower.comp l r) (Lower.comp e f)
  | stabilize {l e : Rel Q} : Generated p l e → Idempotent l → Idempotent e →
      Generated p (Sharp l) e

def Leaktight (p : Lower.Table A Q) : Prop :=
  ∀ l e, Generated p l e → Idempotent l → Idempotent e → NoLeak l e

inductive RawTree (p : Lower.Table A Q) : Nat → List A → Rel Q → Rel Q → Prop where
  | leaf (h : Nat) (w : List A) (short : w.length ≤ 1) :
      RawTree p h w (Lower.supp p w) (Lower.supp p w)
  | binary {h : Nat} {x y : List A} {l e r f : Rel Q} :
      RawTree p h x l e → RawTree p h y r f →
      RawTree p (h+1) (x ++ y) (Lower.comp l r) (Lower.comp e f)
  | wide {h : Nat} {x y : List A} {mid : List (List A)} {l e : Rel Q} :
      Idempotent l → Idempotent e → RawTree p h x l e → RawTree p h y l e →
      mid ≠ [] → (∀ z, z ∈ mid → RawTree p h z l e) →
      RawTree p (h+1) (x ++ (mid.flatten ++ y)) (Sharp l) e

def Factorization (p : Lower.Table A Q) : Prop :=
  ∃ H : Nat, ∀ w, ∃ l e, RawTree p H w l e

theorem validGenerated (s : System p qs d) {l e : Rel Q} (g : Generated p l e) :
    Serial l ∧ (∀ i j, l i j → e i j) := by
  induction g with
  | gen w _ =>
    refine ⟨?_,fun _ _ h => h⟩
    intro i
    apply Classical.byContradiction
    intro bad
    have zero : ∀ j, p w i j = 0 := by
      intro j
      have h := s.nn w i j
      have h' : ¬ 0 < p w i j := fun h => bad ⟨j,h⟩
      grind
    have z : ∀ xs, mass (p w i) xs = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons j js ih => rw [mass,zero,ih]; grind
    have hz := z qs
    rw [s.unitMass] at hz
    exact (by norm_num : (1 : ℝ) ≠ 0) hz
  | mul _ _ a b =>
    constructor
    · intro i
      obtain ⟨k,hk⟩ := a.1 i
      obtain ⟨j,hj⟩ := b.1 k
      exact ⟨j,k,hk,hj⟩
    · rintro i j ⟨k,hk,hj⟩
      exact ⟨k,a.2 _ _ hk,b.2 _ _ hj⟩
  | stabilize _ il _ ih =>
    refine ⟨?_,fun i j h => ih.2 i j h.1⟩
    intro i
    obtain ⟨j,hij,hj⟩ := reach ih.1 il.transitive qs s.full i
    exact ⟨j,hij,hj⟩

theorem labelRaw (s : System p qs d) (leak : Leaktight p) {w : List A}
    {l e : Rel Q} {h : Nat} (tree : RawTree p h w l e) :
    Generated p l e ∧ Lower.Tree p h w l e := by
  induction tree with
  | leaf h w short => exact ⟨.gen w short,.leaf h w short⟩
  | binary _ _ left right => exact ⟨.mul left.1 right.1,.binary left.2 right.2⟩
  | wide il ie _ _ ne _ left right mid =>
    obtain ⟨tot,inc⟩ := validGenerated s left.1
    have good := ofIdempotent tot il ie (fun {i j} hij => inc i j hij)
      (leak _ _ left.1 il ie)
    exact ⟨.stabilize left.1 il ie,
      .wide good il ie left.2 right.2 ne (fun v hv => (mid v hv).2)⟩

theorem certify (s : System p qs d) (trees : Factorization p)
    (leak : Leaktight p) : Forest p := by
  obtain ⟨H,hH⟩ := trees
  refine ⟨H,?_⟩
  intro w
  obtain ⟨l,e,t⟩ := hH w
  exact ⟨l,e,(labelRaw s leak t).2⟩

theorem leaktight_matrix (s : System p qs d) (trees : Factorization p)
    (leak : Leaktight p) (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ rep : M.Q → List A,
      (∀ w, M.run (rep (M.run w)) = M.run w) ∧
      ∀ w i j, p w i j - t < p (rep (M.run w)) i j ∧
        p (rep (M.run w)) i j < p w i j + t :=
  matrixApprox s (certify s trees leak) t ht

theorem leaktight_regular (s : System p qs d) (trees : Factorization p)
    (leak : Leaktight p) (i : Q) (accept : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    Separates (fun w => mean (p w i) (indicator accept).val qs) x y :=
  regularApprox s (certify s trees leak) i accept x y hy

end LT

/-! # Uniform bounded-height factorization over a finite monoid
Only idempotence of the stabilized value and two absorption laws are required.
The statement gives existence of a uniform bound, not the sharp numerical constant.
-/

/-! ## Finite monoids with an idempotent contraction -/
namespace FT

structure Alg (S : Type) where
  one : S
  mul : S → S → S
  sharp : S → S
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul one a = a
  right : ∀ a, mul a one = a
  all : List S
  full : ∀ a, a ∈ all
  absorbL : ∀ e, mul e e = e → mul (sharp e) e = sharp e
  absorbR : ∀ e, mul e e = e → mul e (sharp e) = sharp e
  stable : ∀ e, mul e e = e → mul (sharp e) (sharp e) = sharp e

variable {S : Type}

structure Rank (a : Alg S) where
  r : S → Nat
  bound : Nat
  cap : ∀ x, r x < bound
  first : ∀ x y, r (a.mul x y) ≤ r x
  last : ∀ x y, r (a.mul x y) ≤ r y
  lower : ∀ e, a.mul e e = e → a.sharp e ≠ e → r (a.sharp e) < r e
  loop : ∀ p q x y, a.mul p x = p → a.mul x q = q → a.mul p y = p → a.mul y q = q →
    r x = r p → r y = r q → a.mul x y = x ∧ a.mul x y = y

inductive Tree (a : Alg S) : Nat → List S → S → Prop where
  | leaf (h : Nat) (x : S) : Tree a h [x] x
  | bin {h : Nat} {u v : List S} {x y : S} :
      Tree a h u x → Tree a h v y → Tree a (h+1) (u ++ v) (a.mul x y)
  | wide {h : Nat} {u v : List S} {mid : List (List S)} {e : S} :
      a.mul e e = e → Tree a h u e → Tree a h v e →
      mid ≠ [] → (∀ w, w ∈ mid → Tree a h w e) →
      Tree a (h+1) (u ++ (mid.flatten ++ v)) (a.sharp e)

def Bounded (a : Alg S) : Prop :=
  ∃ H : Nat, ∀ w : List S, w ≠ [] → ∃ x, Tree a H w x

end FT

/-! ## A rank from principal ideals -/
/-!
  A rank for finite stabilisation monoids. Measure a subset by the
  shortest list covering it. This avoids any decidable equality
  requirement and permits repetitions in the ambient enumeration.
-/
namespace FT
namespace RankWitness

variable {S : Type}

def Covers (P : S → Prop) (xs : List S) : Prop :=
  ∀ z, P z → z ∈ xs

theorem shortestExists (a : Alg S) (P : S → Prop) :
    ∃ xs : List S, Covers P xs ∧ ∀ ys, Covers P ys → xs.length ≤ ys.length := by
  have aux : ∀ n : Nat, ∀ xs : List S, Covers P xs → xs.length ≤ n →
      ∃ zs : List S, Covers P zs ∧ ∀ ys, Covers P ys → zs.length ≤ ys.length := by
    intro n
    induction n with
    | zero =>
      intro xs cx hx
      exact ⟨xs, cx, by intro ys _; omega⟩
    | succ n ih =>
      intro xs cx hx
      by_cases small : ∃ ys : List S, Covers P ys ∧ ys.length ≤ n
      · obtain ⟨ys, cy, hy⟩ := small
        exact ih ys cy hy
      · refine ⟨xs, cx, ?_⟩
        intro ys cy
        have hnot : ¬ ys.length ≤ n := fun hy => small ⟨ys, cy, hy⟩
        omega
  exact aux a.all.length a.all (fun z _ => a.full z) (Nat.le_refl _)

noncomputable def count (a : Alg S) (P : S → Prop) : Nat :=
  (Classical.choose (shortestExists a P)).length

theorem counted (a : Alg S) (P : S → Prop) :
    ∃ xs : List S, Covers P xs ∧ xs.length = count a P :=
  ⟨_, (Classical.choose_spec (shortestExists a P)).1, rfl⟩

theorem countLe (a : Alg S) {P : S → Prop} (xs : List S) (hx : Covers P xs) :
    count a P ≤ xs.length :=
  (Classical.choose_spec (shortestExists a P)).2 xs hx

theorem bounded (a : Alg S) (P : S → Prop) : count a P ≤ a.all.length :=
  countLe a a.all (fun z _ => a.full z)

theorem monotone (a : Alg S) {P R : S → Prop} (sub : ∀ z, P z → R z) :
    count a P ≤ count a R := by
  obtain ⟨xs, cx, len⟩ := counted a R
  rw [← len]
  exact countLe a xs (fun z hz => cx z (sub z hz))

theorem imageBound (a : Alg S) {P R : S → Prop} (f : S → S)
    (onto : ∀ z, P z → ∃ u, R u ∧ f u = z) :
    count a P ≤ count a R := by
  obtain ⟨xs, cx, len⟩ := counted a R
  have cy : Covers P (xs.map f) := by
    intro z hz
    obtain ⟨u, hu, he⟩ := onto z hz
    exact List.mem_map.mpr ⟨u, cx u hu, he⟩
  have h := countLe a (xs.map f) cy
  rw [List.length_map, len] at h
  exact h

theorem dropOnce (x : S) (xs : List S) (mem : x ∈ xs) :
    ∃ ys : List S, ys.length < xs.length ∧ ∀ z, z ∈ xs → z ≠ x → z ∈ ys := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with hit | tail
    · refine ⟨xs, by simp, ?_⟩
      intro z hz ne
      rcases List.mem_cons.mp hz with eq | h
      · exact False.elim (ne (eq.trans hit.symm))
      · exact h
    · obtain ⟨ys, lt, keep⟩ := ih tail
      refine ⟨a :: ys, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro z hz ne
        apply List.mem_cons.mpr
        rcases List.mem_cons.mp hz with eq | h
        · exact Or.inl eq
        · exact Or.inr (keep z h ne)

theorem saturated (a : Alg S) {P R : S → Prop} (sub : ∀ z, P z → R z)
    (rev : count a R ≤ count a P) (x : S) (hx : R x) : P x := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨xs, cx, len⟩ := counted a R
  obtain ⟨ys, lt, keep⟩ := dropOnce x xs (cx x hx)
  have cy : Covers P ys := by
    intro z hz
    apply keep z (cx z (sub z hz))
    intro eq
    subst z
    exact missing hz
  have h := countLe a ys cy
  omega

def rightIdeal (a : Alg S) (x z : S) : Prop := ∃ t, a.mul x t = z
def leftIdeal (a : Alg S) (x z : S) : Prop := ∃ t, a.mul t x = z

noncomputable def score (a : Alg S) (x : S) : Nat :=
  count a (rightIdeal a x) + count a (leftIdeal a x)

theorem subRight (a : Alg S) (x y : S) :
    ∀ z, rightIdeal a (a.mul x y) z → rightIdeal a x z := by
  rintro z ⟨t, h⟩
  exact ⟨a.mul y t, (a.assoc x y t).symm.trans h⟩

theorem subLeft (a : Alg S) (x y : S) :
    ∀ z, leftIdeal a (a.mul x y) z → leftIdeal a y z := by
  rintro z ⟨t, h⟩
  exact ⟨a.mul t x, (a.assoc t x y).trans h⟩

theorem imageRight (a : Alg S) (x y : S) :
    count a (rightIdeal a (a.mul x y)) ≤ count a (rightIdeal a y) := by
  apply imageBound a (a.mul x)
  rintro z ⟨t, h⟩
  exact ⟨a.mul y t, ⟨t, rfl⟩, (a.assoc x y t).symm.trans h⟩

theorem imageLeft (a : Alg S) (x y : S) :
    count a (leftIdeal a (a.mul x y)) ≤ count a (leftIdeal a x) := by
  apply imageBound a (fun u => a.mul u y)
  rintro z ⟨t, h⟩
  exact ⟨a.mul t x, ⟨t, rfl⟩, (a.assoc t x y).trans h⟩

theorem firstBound (a : Alg S) (x y : S) : score a (a.mul x y) ≤ score a x :=
  Nat.add_le_add (monotone a (subRight a x y)) (imageLeft a x y)

theorem lastBound (a : Alg S) (x y : S) : score a (a.mul x y) ≤ score a y :=
  Nat.add_le_add (imageRight a x y) (monotone a (subLeft a x y))

theorem recoverRight (a : Alg S) (x y : S) (eq : score a (a.mul x y) = score a x) :
    ∃ t, a.mul (a.mul x y) t = x := by
  have other := imageLeft a x y
  unfold score at eq
  exact saturated a (subRight a x y) (by omega) x ⟨a.one, a.right x⟩

theorem recoverLeft (a : Alg S) (x y : S) (eq : score a (a.mul x y) = score a y) :
    ∃ t, a.mul t (a.mul x y) = y := by
  have other := imageRight a x y
  unfold score at eq
  exact saturated a (subLeft a x y) (by omega) y ⟨a.one, a.left y⟩

theorem dropSharp (a : Alg S) (e : S) (id : a.mul e e = e)
    (change : a.sharp e ≠ e) : score a (a.sharp e) < score a e := by
  have weak := lastBound a (a.sharp e) e
  rw [a.absorbL e id] at weak
  have ne : score a (a.sharp e) ≠ score a e := by
    intro eq
    have same : score a (a.mul (a.sharp e) e) = score a e := by
      rw [a.absorbL e id, eq]
    obtain ⟨t, ht⟩ := recoverLeft a (a.sharp e) e same
    rw [a.absorbL e id] at ht
    apply change
    calc
      a.sharp e = a.mul e (a.sharp e) := (a.absorbR e id).symm
      _ = a.mul (a.mul t (a.sharp e)) (a.sharp e) :=
        congrArg (fun z => a.mul z (a.sharp e)) ht.symm
      _ = a.mul t (a.sharp e) := by rw [a.assoc, a.stable e id]
      _ = e := ht
  omega

theorem loopEq (a : Alg S) (p q x y : S)
    (px : a.mul p x = p) (xq : a.mul x q = q)
    (py : a.mul p y = p) (yq : a.mul y q = q)
    (rx : score a x = score a p) (ry : score a y = score a q) :
    a.mul x y = x ∧ a.mul x y = y := by
  obtain ⟨u, hu⟩ := recoverLeft a p x (by rw [px, rx])
  obtain ⟨v, hv⟩ := recoverRight a y q (by rw [yq, ry])
  rw [px] at hu
  rw [yq] at hv
  constructor
  · calc
      a.mul x y = a.mul (a.mul u p) y := congrArg (fun z => a.mul z y) hu.symm
      _ = a.mul u p := by rw [a.assoc, py]
      _ = x := hu
  · calc
      a.mul x y = a.mul x (a.mul q v) := congrArg (a.mul x) hv.symm
      _ = a.mul q v := by rw [← a.assoc, xq]
      _ = y := hv

end RankWitness

noncomputable def mkRank {S : Type} (a : Alg S) : Rank a where
  r := RankWitness.score a
  bound := a.all.length + a.all.length + 1
  cap x := Nat.lt_succ_of_le (Nat.add_le_add
    (RankWitness.bounded a (RankWitness.rightIdeal a x))
    (RankWitness.bounded a (RankWitness.leftIdeal a x)))
  first := RankWitness.firstBound a
  last := RankWitness.lastBound a
  lower := RankWitness.dropSharp a
  loop := RankWitness.loopEq a

end FT

/-! ## Height padding and homogeneous blocks -/
namespace FT

theorem liftTree {S : Type} {a : Alg S} {h k : Nat} {w : List S} {e : S}
    (t : Tree a h w e) (le : h ≤ k) : Tree a k w e := by
  induction t generalizing k with
  | leaf _ x => exact .leaf k x
  | bin _ _ ihu ihv =>
    cases k with
    | zero => omega
    | succ k => exact .bin (ihu (by omega)) (ihv (by omega))
  | wide idem _ _ ne _ ihu ihv ihm =>
    cases k with
    | zero => omega
    | succ k =>
      exact .wide idem (ihu (by omega)) (ihv (by omega)) ne
        (fun v hv => ihm v hv (by omega))

private theorem packSnoc {A : Type} (x : A) (xs : List A) :
    ∃ ys : List A, ∃ z : A, x :: xs = ys ++ [z] := by
  induction xs generalizing x with
  | nil => exact ⟨[], x, rfl⟩
  | cons y ys ih =>
    obtain ⟨p, z, eq⟩ := ih y
    exact ⟨x :: p, z, congrArg (List.cons x) eq⟩

theorem pack {S : Type} {a : Alg S} {h : Nat} {e : S} {ws : List (List S)}
    (idem : a.mul e e = e) (ne : ws ≠ []) (all : ∀ w, w ∈ ws → Tree a h w e) :
    Tree a (h+1) ws.flatten e ∨ (a.sharp e ≠ e ∧ Tree a (h+1) ws.flatten (a.sharp e)) := by
  cases ws with
  | nil => exact False.elim (ne rfl)
  | cons u us =>
    have tu := all u (by simp)
    cases us with
    | nil =>
      left
      simpa using liftTree tu (Nat.le_succ h)
    | cons v vs =>
      have tv := all v (by simp)
      cases vs with
      | nil =>
        left
        simpa [idem] using Tree.bin tu tv
      | cons y ys =>
        obtain ⟨p, z, eq⟩ := packSnoc y ys
        rw [eq] at all ⊢
        have tz := all z (by simp)
        have hm : ∀ w, w ∈ v :: p → Tree a h w e := by
          intro w hw
          apply all
          simp only [List.mem_cons, List.mem_append] at hw ⊢
          exact Or.inr (hw.imp_right Or.inl)
        have tw : Tree a (h+1) (u :: v :: (p ++ [z])).flatten (a.sharp e) := by
          simpa [List.flatten_append] using Tree.wide idem tu tz (by simp : v :: p ≠ []) hm
        by_cases fix : a.sharp e = e
        · left
          rw [fix] at tw
          exact tw
        · exact Or.inr ⟨fix, tw⟩

end FT

/-! ## Words of already constructed trees -/
namespace FT
variable {S : Type} {a : Alg S}
abbrev Word (S : Type) := List (List S × S)
noncomputable def flat (w : Word S) : List S := (w.map Prod.fst).flatten
noncomputable def val (a : Alg S) (w : Word S) : S := w.foldr (fun z v => a.mul z.2 v) a.one

@[simp] theorem flatAdd (x y : Word S) : flat (x ++ y) = flat x ++ flat y := by
  simp [flat]
@[simp] theorem valOne (x : List S × S) : val a [x] = x.2 := by
  simp [val,a.right]
@[simp] theorem valAdd (x y : Word S) : val a (x ++ y) = a.mul (val a x) (val a y) := by
  induction x with
  | nil => exact (a.left _).symm
  | cons b l ih =>
    change a.mul b.2 (val a (l ++ y)) = a.mul (a.mul b.2 (val a l)) (val a y)
    rw [ih,a.assoc]

def Good (R : Rank a) (h k : Nat) (w : Word S) : Prop :=
  ∀ z, z ∈ w → Tree a h z.1 z.2 ∧ R.r z.2 ≤ k

def Fall (R : Rank a) (k b : Nat) (w : Word S) : Prop :=
  ∃ u v : Word S, ∃ x, w = u ++ v ∧ u ≠ [] ∧ Tree a b (flat u) x ∧ R.r x < k

def Win (R : Rank a) (k b : Nat) (w : Word S) : Prop :=
  Tree a b (flat w) (val a w) ∨ Fall R k b w

def Smooth (R : Rank a) : Prop :=
  ∀ h k : Nat, ∃ b : Nat, ∀ w : Word S, w ≠ [] → Good R h k w →
    R.r (val a w) = k → Win R k b w
end FT

/-! ## Paths with restricted internal vertices -/
namespace FT
variable {V X : Type}
inductive Path (E : V → V → X → Prop) (cs : List V) : V → V → List X → Prop where
  | one {p q : V} {x : X} : E p q x → Path E cs p q [x]
  | step {p q r : V} {x : X} {xs : List X} :
      E p q x → q ∈ cs → Path E cs q r xs → Path E cs p r (x :: xs)

def SplitPath (E : V → V → X → Prop) (cs : List V) (c p q : V) (w : List X) : Prop :=
  Path E cs p q w ∨ ∃ u v : List X, ∃ ws : List (List X),
    w = u ++ (ws.flatten ++ v) ∧ Path E cs p c u ∧ Path E cs c q v ∧
    ∀ z, z ∈ ws → Path E cs c c z
end FT

/-! ## Prefix and suffix products as cut colors -/
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}

def Edge (R : Rank a) (h k : Nat) (p q : S × S) (z : List S × S) : Prop :=
  Tree a h z.1 z.2 ∧ R.r z.2 ≤ k ∧
  a.mul p.1 z.2 = q.1 ∧ a.mul z.2 q.2 = p.2 ∧
  k ≤ R.r q.1 ∧ k ≤ R.r p.2

variable {p q c : S × S} {cs : List (S × S)} {w : Word S}

theorem pathFacts (t : Path (Edge R h k) cs p q w) :
    a.mul p.1 (val a w) = q.1 ∧ a.mul (val a w) q.2 = p.2 ∧
    k ≤ R.r q.1 ∧ k ≤ R.r p.2 ∧ R.r (val a w) ≤ k := by
  induction t with
  | one e =>
    rw [valOne]
    exact ⟨e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2,e.2.1⟩
  | @step p q r x xs e _ _ ih =>
    change a.mul p.1 (a.mul x.2 (val a xs)) = r.1 ∧
      a.mul (a.mul x.2 (val a xs)) r.2 = p.2 ∧
      k ≤ R.r r.1 ∧ k ≤ R.r p.2 ∧ R.r (a.mul x.2 (val a xs)) ≤ k
    exact ⟨by rw [← a.assoc,e.2.2.1,ih.1],
      by rw [a.assoc,ih.2.1,e.2.2.2.1],ih.2.2.1,e.2.2.2.2.2,
      Nat.le_trans (R.first _ _) e.2.1⟩

theorem loopFacts {z : Word S} (t : Path (Edge R h k) cs c c w)
    (u : Path (Edge R h k) cs c c z) :
    a.mul (val a w) (val a z) = val a w ∧ val a z = val a w ∧ R.r (val a w) = k := by
  obtain ⟨l,r,lk,_,wk⟩ := pathFacts t
  obtain ⟨l',r',_,rk,zk⟩ := pathFacts u
  have hw := R.last c.1 (val a w)
  have hz := R.first (val a z) c.2
  rw [l] at hw
  rw [r'] at hz
  obtain ⟨i,j⟩ := R.loop _ _ _ _ l r l' r' (by omega) (by omega)
  exact ⟨i,j.symm.trans i,by omega⟩

noncomputable def colors (a : Alg S) := a.all.flatMap (fun x => a.all.map (fun y => (x,y)))

theorem allColors (u : S × S) : u ∈ colors a :=
  List.mem_flatMap.mpr ⟨u.1,a.full _,List.mem_map.mpr ⟨u.2,a.full _,rfl⟩⟩

theorem toPath (non : w ≠ []) (ok : Good R h k w) (l r : S)
    (hl : k ≤ R.r (a.mul l (val a w))) (hr : k ≤ R.r (a.mul (val a w) r)) :
    Path (Edge R h k) (colors a) (l,a.mul (val a w) r) (a.mul l (val a w),r) w := by
  induction w generalizing l with
  | nil => contradiction
  | cons z zs ih =>
    have hz := ok z (by simp)
    by_cases h0 : zs = []
    · subst zs
      rw [valOne] at hl hr ⊢
      exact .one ⟨hz.1,hz.2,rfl,rfl,hl,hr⟩
    · have tail : Good R h k zs := fun y hy => ok y (List.mem_cons_of_mem _ hy)
      change k ≤ R.r (a.mul l (a.mul z.2 (val a zs))) at hl
      change k ≤ R.r (a.mul (a.mul z.2 (val a zs)) r) at hr
      change Path _ _ (l,a.mul (a.mul z.2 (val a zs)) r)
        (a.mul l (a.mul z.2 (val a zs)),r) (z :: zs)
      rw [← a.assoc] at hl
      rw [a.assoc] at hr
      rw [a.assoc,← a.assoc l]
      exact .step ⟨hz.1,hz.2,rfl,rfl,Nat.le_trans hl (R.first _ _),hr⟩
        (allColors _) (ih h0 tail _ hl (Nat.le_trans hr (R.last _ _)))

end FT

/-! ## Elimination of an internal color -/
namespace FT

theorem pathNe {V X : Type} {E : V → V → X → Prop} {cs : List V}
    {p q : V} {w : List X} (path : Path E cs p q w) : w ≠ [] := by
  cases path <;> exact List.cons_ne_nil _ _

theorem splitPath {V X : Type} {E : V → V → X → Prop} {cs : List V}
    {c p q : V} {w : List X} (path : Path E (c :: cs) p q w) :
    SplitPath E cs c p q w := by
  induction path with
  | one edge => exact Or.inl (.one edge)
  | @step p q r x xs edge mem _ ih =>
    rcases List.mem_cons.mp mem with h | rest
    · subst q
      rcases ih with tail | ⟨u, v, ws, eq, hu, hv, loops⟩
      · exact Or.inr ⟨[x], xs, [], rfl, .one edge, tail, by simp⟩
      · refine Or.inr ⟨[x], v, u :: ws, ?_, .one edge, hv, ?_⟩
        · simp [eq, List.append_assoc]
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hu
          · exact loops z hz
    · rcases ih with tail | ⟨u, v, ws, eq, hu, hv, loops⟩
      · exact Or.inl (.step edge rest tail)
      · exact Or.inr ⟨x :: u, v, ws, congrArg (List.cons x) eq,
          .step edge rest hu, hv, loops⟩

end FT

/-! ## Combining loops and detecting rank drops -/
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}

theorem firstMiss {X : Type} (P : X → Prop) (xs : List X) :
    (∀ x, x ∈ xs → P x) ∨
    ∃ us vs : List X, ∃ z, xs = us ++ z :: vs ∧ (∀ x, x ∈ us → P x) ∧ ¬P z := by
  induction xs with
  | nil => exact .inl (by simp)
  | cons x xs ih =>
    by_cases hx : P x
    · rcases ih with yes | ⟨us,vs,z,rfl,all,bad⟩
      · exact .inl (by simp only [List.mem_cons]; rintro y (rfl|hy); exact hx; exact yes y hy)
      · refine .inr ⟨x::us,vs,z,rfl,?_,bad⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        · exact all _ hy
    · exact .inr ⟨[],xs,x,rfl,by simp,hx⟩

theorem flatList (ws : List (Word S)) : (ws.map flat).flatten = flat ws.flatten := by
  induction ws with
  | nil => rfl
  | cons u us ih => simp [ih]

theorem valList {ws : List (Word S)} {e : S}
    (idem : a.mul e e = e) (ne : ws ≠ []) (all : ∀ x, x ∈ ws → val a x = e) :
    val a ws.flatten = e := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    have eq := all w (by simp)
    by_cases n : ws = []
    · subst ws
      simpa using eq
    rw [List.flatten_cons,valAdd,eq,ih n (fun x hx => all x (List.mem_cons_of_mem _ hx)),idem]

theorem fallRight {w : Word S} (z : Fall R k b w) (v : Word S) : Fall R k b (w ++ v) := by
  obtain ⟨x,y,t,rfl,ne,tree,lt⟩ := z
  exact ⟨x,y ++ v,t,List.append_assoc _ _ _,ne,tree,lt⟩

theorem fallLeft {w u : Word S} {x : S} (left : Tree a b (flat u) x) (z : Fall R k b w) :
    Fall R k (b+1) (u ++ w) := by
  obtain ⟨v,y,t,rfl,ne,tree,lt⟩ := z
  refine ⟨u ++ v,y,a.mul x t,(List.append_assoc _ _ _).symm,?_,?_,Nat.lt_of_le_of_lt (R.last _ _) lt⟩
  · simp [ne]
  · rw [flatAdd]
    exact .bin left tree

end FT
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}

variable {t : Nat} {u v : Word S}
theorem fallLift (z : Fall R k b u) (le : b ≤ t) : Fall R k t u := by
  obtain ⟨x,y,e,eq,ne,tr,lo⟩ := z
  exact ⟨x,y,e,eq,ne,liftTree tr le,lo⟩

theorem winLift (z : Win R k b u) (le : b ≤ t) : Win R k t u :=
  z.imp (fun tr => liftTree tr le) (fun f => fallLift f le)

theorem winJoin (x : Win R k b u) (y : Win R k b v) : Win R k (b+1) (u ++ v) := by
  rcases x with l | f
  · rcases y with r | f
    · left
      rw [flatAdd,valAdd]
      exact .bin l r
    · exact .inr (fallLeft l f)
  · exact .inr (fallLift (fallRight f _) (Nat.le_succ _))
end FT
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}

theorem loopsPack {ws : List (Word S)} {e : S}
    (idem : a.mul e e = e) (rk : R.r e = k) (ne : ws ≠ [])
    (non : ∀ w, w ∈ ws → w ≠ []) (all : ∀ w, w ∈ ws → Tree a b (flat w) e) :
    Tree a (b+1) (flat ws.flatten) e ∨ Fall R k (b+1) ws.flatten := by
  have nz : ws.flatten ≠ [] := by
    cases ws with
    | nil => contradiction
    | cons t ts =>
      have ht := non t (by simp)
      simp [ht]
  have ok : ∀ w, w ∈ ws.map flat → Tree a b w e := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact all v hv
  have z := pack idem (by simpa using ne) ok
  rw [flatList] at z
  rcases z with tree | ⟨diff,tree⟩
  · exact .inl tree
  · exact .inr ⟨_,[],_,(List.append_nil _).symm,nz,tree,rk ▸ R.lower e idem diff⟩

theorem loopRun {ws : List (Word S)} {e : S}
    (idem : a.mul e e = e) (rk : R.r e = k) (ne : ws ≠ [])
    (non : ∀ w, w ∈ ws → w ≠ []) (eq : ∀ w, w ∈ ws → val a w = e)
    (solved : ∀ w, w ∈ ws → Win R k b w) :
    Win R k (b+2) ws.flatten := by
  rcases firstMiss (fun w : Word S => Tree a b (flat w) e) ws with yes | ⟨us,vs,z,rfl,ok,bad⟩
  · rcases loopsPack idem rk ne non yes with t|f
    · left
      rw [valList idem ne eq]
      exact liftTree t (by omega)
    · exact .inr (fallLift f (by omega))
  · have hz : z ∈ us ++ z :: vs := by simp
    have drop : Fall R k b z := (solved z hz).resolve_left (by rw [eq z hz]; exact bad)
    right
    rw [List.flatten_append,List.flatten_cons]
    have d := fallRight drop vs.flatten
    by_cases emp : us = []
    · subst us
      exact fallLift d (by omega)
    · rcases loopsPack idem rk emp (fun w hw => non w (List.mem_append_left _ hw)) ok with t|f
      · exact fallLeft t (fallLift d (by omega))
      · exact fallLift (fallRight f _) (by omega)

end FT

/-! ## Induction on available colors -/
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}

theorem pathRun (cs : List (S × S)) :
    ∀ {p q : S × S} {w : Word S}, Path (Edge R h k) cs p q w →
      Win R k (h + 4 * cs.length) w := by
  induction cs with
  | nil =>
    intro p q w path
    cases path with
    | one e =>
      left
      rw [valOne]
      simpa [flat] using e.1
    | step _ mem _ => contradiction
  | cons c cs ih =>
    intro p q w path
    let b := h + 4 * cs.length
    rw [List.length_cons]
    rcases splitPath path with short | ⟨u,v,ws,rfl,hu,hv,loops⟩
    · exact winLift (ih short) (by omega)
    have lu : Win R k b u := ih hu
    have rv : Win R k b v := ih hv
    cases ws with
    | nil =>
      rw [List.flatten_nil,List.nil_append]
      exact winLift (winJoin lu rv) (by omega)
    | cons z zs =>
      have hz := loops z (by simp)
      obtain ⟨idem,_,rk⟩ := loopFacts hz hz
      have run : Win R k (b+2) (z::zs).flatten :=
        loopRun idem rk (by simp) (fun x hx => pathNe (loops x hx))
          (fun x hx => (loopFacts hz (loops x hx)).2.1)
          (fun x hx => ih (loops x hx))
      have tail := winJoin run (winLift rv (by omega))
      exact winLift (winJoin (winLift lu (by omega)) tail) (by omega)

theorem smoothAll (R : Rank a) : Smooth R := by
  intro h k
  refine ⟨h + 4 * (colors a).length,?_⟩
  intro w ne good rk
  have t := toPath ne good a.one a.one (by rw [a.left,rk]) (by rw [a.right,rk])
  exact pathRun _ t

end FT

/-! ## Induction on rank -/
/-! Turning the equal-rank case into a uniform height bound.
    First consume a maximal prefix of unchanged rank. A failed prefix
    supplies a tree of strictly smaller rank. Gather these trees into a
    new word and leave at most one final tree outside that word. -/
namespace FT
namespace FinishRank
variable {S : Type} {a : Alg S} (R : Rank a)

def ReadAt (h k b : Nat) : Prop :=
  ∀ w : Word S, w ≠ [] → Good R h k w → Win R k b w

def EqualAt (h k b : Nat) : Prop :=
  ∀ w : Word S, w ≠ [] → Good R h k w → R.r (val a w) = k → Win R k b w

theorem flatSingle (z : List S × S) : flat [z] = z.1 := by
  simp [flat]

theorem flatStep (z : List S × S) (zs : Word S) :
    flat (z :: zs) = z.1 ++ flat zs := by
  simp [flat]

theorem extendFall {k b c : Nat} {u : Word S}
    (f : Fall R k b u) (v : Word S) (le : b ≤ c) : Fall R k c (u ++ v) := by
  obtain ⟨x, y, z, eq, ne, t, lt⟩ := f
  exact ⟨x, y ++ v, z, by rw [eq, List.append_assoc], ne, liftTree t le, lt⟩

/-- Scan to the end, or stop just before the first strict decrease. -/
theorem scan {h k b : Nat} (same : EqualAt R h k b)
    (rest front : Word S) (ne : front ≠ []) (rk : R.r (val a front) = k)
    (ok : Good R h k (front ++ rest)) :
    Win R k (b+h+1) (front ++ rest) := by
  induction rest generalizing front with
  | nil =>
    rw [List.append_nil] at ok ⊢
    rcases same front ne ok rk with t | f
    · exact Or.inl (liftTree t (by omega))
    · right
      obtain ⟨x, y, z, eq, nx, tx, lt⟩ := f
      exact ⟨x, y, z, eq, nx, liftTree tx (by omega), lt⟩
  | cons z zs ih =>
    have eq : front ++ (z :: zs) = (front ++ [z]) ++ zs := by simp
    have ne' : front ++ [z] ≠ [] := by simp
    by_cases r : R.r (val a (front ++ [z])) = k
    · rw [eq] at ok ⊢
      exact ih (front ++ [z]) ne' r ok
    · have gf : Good R h k front :=
        fun b' hb => ok b' (List.mem_append.mpr (Or.inl hb))
      right
      rcases same front ne gf rk with t | f
      · have tr := (ok z (List.mem_append.mpr (Or.inr (by simp)))).1
        have weak : R.r (val a (front ++ [z])) ≤ k := by
          rw [valAdd]
          exact Nat.le_trans (R.first _ _) (Nat.le_of_eq rk)
        refine ⟨front ++ [z], zs, val a (front ++ [z]), eq, ne', ?_, by omega⟩
        rw [flatAdd, flatSingle, valAdd, valOne]
        exact Tree.bin (liftTree t (by omega)) (liftTree tr (by omega))
      · exact extendFall R f (z :: zs) (by omega)

theorem anyRank (sm : Smooth R) (h k : Nat) : ∃ b, ReadAt R h k b := by
  obtain ⟨b, eq⟩ := sm h k
  refine ⟨b+h+1, ?_⟩
  intro w ne ok
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons z zs =>
    obtain ⟨t, le⟩ := ok z (by simp)
    by_cases rk : R.r z.2 = k
    · exact scan R eq zs [z] (by simp) (by rw [valOne]; exact rk) ok
    · right
      refine ⟨[z], zs, z.2, rfl, by simp, ?_, by omega⟩
      rw [flatSingle]
      exact liftTree t (by omega)

/-- A suffix may be empty after the final fall. In that case the last
    falling tree itself serves as the final tree. -/
theorem gather {h k b : Nat} (rd : ReadAt R h (k+1) b)
    (n : Nat) (w : Word S) (ne : w ≠ []) (ok : Good R h (k+1) w)
    (le : w.length ≤ n) :
    ∃ (zs : Word S) (t : List S) (x : S),
      flat w = flat zs ++ t ∧ Good R b k zs ∧ Tree a b t x := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact False.elim (ne rfl)
    | cons z zs => simp at le
  | succ n ih =>
    rcases rd w ne ok with doneTree | f
    · exact ⟨[], flat w, val a w, rfl, by intro z hz; simp at hz, doneTree⟩
    obtain ⟨u, v, y, eq, nu, tu, lt⟩ := f
    by_cases nv : v = []
    · rw [nv, List.append_nil] at eq
      exact ⟨[], flat u, y, by rw [eq]; rfl, by intro z hz; simp at hz, tu⟩
    · have pos : 0 < u.length := by
        cases u with
        | nil => exact False.elim (nu rfl)
        | cons z zs => simp
      have lv : v.length ≤ n := by
        rw [eq, List.length_append] at le
        omega
      have gv : Good R h (k+1) v := by
        intro z hz
        apply ok
        rw [eq]
        exact List.mem_append.mpr (Or.inr hz)
      obtain ⟨zs, t, x, et, gz, tx⟩ := ih v nv gv lv
      refine ⟨(flat u, y) :: zs, t, x, ?_, ?_, tx⟩
      · rw [eq, flatAdd, et, flatStep, List.append_assoc]
      · intro z hz
        rcases List.mem_cons.mp hz with he | hm
        · subst z
          exact ⟨tu, Nat.le_of_lt_succ lt⟩
        · exact gz z hm

theorem build (sm : Smooth R) (k : Nat) :
    ∀ h, ∃ c, ∀ w : Word S, w ≠ [] → Good R h k w →
      ∃ x, Tree a c (flat w) x := by
  induction k with
  | zero =>
    intro h
    obtain ⟨b, rd⟩ := anyRank R sm h 0
    refine ⟨b, ?_⟩
    intro w ne ok
    rcases rd w ne ok with doneTree | f
    · exact ⟨_, doneTree⟩
    · obtain ⟨u, v, y, _, _, _, lt⟩ := f
      omega
  | succ k ih =>
    intro h
    obtain ⟨b, rd⟩ := anyRank R sm h (k+1)
    obtain ⟨c, low⟩ := ih b
    refine ⟨c+b+1, ?_⟩
    intro w ne ok
    obtain ⟨zs, t, x, eq, gz, tx⟩ := gather R rd w.length w ne ok (Nat.le_refl _)
    rw [eq]
    by_cases nil : zs = []
    · rw [nil]
      exact ⟨x, liftTree tx (by omega)⟩
    · obtain ⟨y, ty⟩ := low zs nil gz
      exact ⟨a.mul y x, Tree.bin (liftTree ty (by omega)) (liftTree tx (by omega))⟩

noncomputable def leaves (w : List S) : Word S := w.map (fun x => ([x], x))

theorem leavesFlat (w : List S) : flat (leaves w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change flat (([x], x) :: leaves xs) = x :: xs
    rw [flatStep, ih]
    rfl

end FinishRank

theorem finish {S : Type} {a : Alg S} (R : Rank a) (sm : Smooth R) : Bounded a := by
  obtain ⟨c, allWords⟩ := FinishRank.build R sm R.bound 0
  refine ⟨c, ?_⟩
  intro w ne
  have nw : FinishRank.leaves w ≠ [] := by
    intro eq
    apply ne
    rw [← FinishRank.leavesFlat w, eq]
    rfl
  have ok : Good R 0 R.bound (FinishRank.leaves w) := by
    intro z hz
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hz
    subst z
    exact ⟨Tree.leaf 0 x, Nat.le_of_lt (R.cap x)⟩
  have out := allWords (FinishRank.leaves w) nw ok
  rw [FinishRank.leavesFlat] at out
  exact out

end FT

/-! ## Closed factorization and approximation theorems -/
namespace FT
/-- Uniform boundedness, without an asserted numeric height bound. -/
theorem bounded {S : Type} (a : Alg S) : Bounded a :=
  finish (mkRank a) (smoothAll (mkRank a))
end FT

/-!
Instantiating the abstract factorization lemma with pairs of Boolean relations.
Off the serial part of the algebra stabilization is defined to be the identity.
The generated labels encountered over the input alphabet are all serial.
-/
namespace LT
namespace Adapter
open Graph Lower Determinization
variable {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

private abbrev Pair (Q : Type) := Rel Q × Rel Q

private def times (a b : Pair Q) : Pair Q :=
  (comp a.1 b.1, comp a.2 b.2)

private noncomputable def stabilize (a : Pair Q) : Pair Q := by
  classical
  exact if Serial a.1 then (Sharp a.1,a.2) else a

private theorem relationsListed (qs : List Q) (full : ∀ i, i ∈ qs) :
    Listed (Pair Q) := by
  have hs : Listed Q := ⟨qs,full⟩
  obtain ⟨pairs,hpairs⟩ := listedProd hs hs
  obtain ⟨ps,hps⟩ := onPoints pairs
  have fin : Listed (Rel Q) := by
    refine ⟨ps.map (fun p i j => p (i,j)), ?_⟩
    intro R
    obtain ⟨p,hp,he⟩ := hps (fun ij => R ij.1 ij.2)
    refine List.mem_map.mpr ⟨p,hp,?_⟩
    exact funext fun i => funext fun j => propext (he (i,j) (hpairs (i,j)))
  exact listedProd fin fin

private theorem assocRel (r s t : Rel Q) :
    comp (comp r s) t = comp r (comp s t) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨k,⟨l,hil,hlk⟩,hkj⟩
    exact ⟨l,hil,k,hlk,hkj⟩
  · rintro ⟨l,hil,k,hlk,hkj⟩
    exact ⟨k,⟨l,hil,hlk⟩,hkj⟩

private theorem leftRel (r : Rel Q) : comp Eq r = r := by
  funext i j
  simp [comp]

private theorem rightRel (r : Rel Q) : comp r Eq = r := by
  funext i j
  simp [comp]

private theorem idemOf {r : Rel Q} (h : comp r r = r) : Idempotent r :=
  fun i j => Iff.of_eq (congrFun (congrFun h.symm i) j)

private theorem absorb (e : Pair Q) (h : times e e = e) :
    times (stabilize e) e = stabilize e ∧
    times e (stabilize e) = stabilize e ∧
    times (stabilize e) (stabilize e) = stabilize e := by
  classical
  by_cases tot : Serial e.1
  · have lo : Idempotent e.1 := idemOf (congrArg Prod.fst h)
    have hi : comp e.2 e.2 = e.2 := congrArg Prod.snd h
    have tr := lo.transitive
    have loop (j : Q) (hj : Recurrent e.1 j) : e.1 j j := by
      obtain ⟨k,hk⟩ := tot j
      exact tr hk (hj k hk)
    have left : comp (Sharp e.1) e.1 = Sharp e.1 := by
      funext i j
      apply propext
      constructor
      · rintro ⟨k,⟨hik,hk⟩,hkj⟩
        refine ⟨tr hik hkj,?_⟩
        intro l hjl
        exact tr (hk l (tr hkj hjl)) hkj
      · rintro ⟨hij,hj⟩
        exact ⟨j,⟨hij,hj⟩,loop j hj⟩
    have right : comp e.1 (Sharp e.1) = Sharp e.1 := by
      funext i j
      apply propext
      constructor
      · rintro ⟨k,hik,hkj,hj⟩
        exact ⟨tr hik hkj,hj⟩
      · rintro ⟨hij,hj⟩
        exact ⟨j,hij,loop j hj,hj⟩
    have stable : comp (Sharp e.1) (Sharp e.1) = Sharp e.1 := by
      funext i j
      apply propext
      constructor
      · rintro ⟨k,⟨hik,_⟩,hkj,hj⟩
        exact ⟨tr hik hkj,hj⟩
      · rintro ⟨hij,hj⟩
        exact ⟨j,⟨hij,hj⟩,loop j hj,hj⟩
    rw [stabilize, ite_eq_left tot]
    exact ⟨Prod.ext left hi,Prod.ext right hi,Prod.ext stable hi⟩
  · rw [stabilize, ite_eq_right tot]
    exact ⟨h,h,h⟩

private theorem algebra (qs : List Q) (full : ∀ i, i ∈ qs) :
    ∃ a : FT.Alg (Pair Q), a.mul = times ∧ a.sharp = stabilize := by
  obtain ⟨all,hall⟩ := relationsListed qs full
  let a : FT.Alg (Pair Q) := {
    one := (Eq,Eq)
    mul := times
    sharp := stabilize
    assoc := fun x y z =>
      Prod.ext (assocRel x.1 y.1 z.1) (assocRel x.2 y.2 z.2)
    left := fun x => Prod.ext (leftRel x.1) (leftRel x.2)
    right := fun x => Prod.ext (rightRel x.1) (rightRel x.2)
    all := all
    full := hall
    absorbL := fun e h => (absorb e h).1
    absorbR := fun e h => (absorb e h).2.1
    stable := fun e h => (absorb e h).2.2
  }
  exact ⟨a,rfl,rfl⟩

-- Pull cuts back along a map of alphabets, without assuming injectivity.
private theorem splitMap {B : Type} (f : A → B) (x y : List B)
    (w : List A) (h : w.map f = x ++ y) :
    ∃ u v, u.map f = x ∧ v.map f = y ∧ w = u ++ v := by
  induction x generalizing w with
  | nil => exact ⟨[],w,rfl,by simpa using h,rfl⟩
  | cons a x ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.map_cons, List.cons_append,List.cons.injEq] at h
      obtain ⟨u,v,hu,hv,e⟩ := ih w h.2
      exact ⟨b::u,v,by simp [hu,h.1],hv,by rw [e]; rfl⟩

private theorem splitBlocks {B : Type} (f : A → B) (ts : List (List B))
    (w : List A) (h : w.map f = ts.flatten) :
    ∃ us : List (List A), w = us.flatten ∧ us.map (List.map f) = ts := by
  induction ts generalizing w with
  | nil => exact ⟨[],by simpa using h,rfl⟩
  | cons t ts ih =>
    rw [List.flatten_cons] at h
    obtain ⟨u,v,hu,hv,rfl⟩ := splitMap f t ts.flatten w h
    obtain ⟨us,rfl,hm⟩ := ih v hv
    exact ⟨u::us,rfl,by simp [hu,hm]⟩

private theorem generated {h : Nat} {w : List A} {l e : Rel Q}
    (t : RawTree p h w l e) : Generated p l e := by
  induction t with
  | leaf _ w h => exact .gen w h
  | binary _ _ ih jh => exact .mul ih jh
  | wide il ie _ _ _ _ ih _ _ => exact .stabilize ih il ie

private def symb (p : Lower.Table A Q) (x : A) : Pair Q :=
  (Lower.supp p [x],Lower.supp p [x])

private theorem convert (s : System p qs d) (a : FT.Alg (Pair Q))
    (ma : a.mul = times) (sa : a.sharp = stabilize)
    {h : Nat} {ts : List (Pair Q)} {z : Pair Q} (t : FT.Tree a h ts z) :
    ∀ w : List A, w.map (symb p) = ts → RawTree p h w z.1 z.2 := by
  induction t with
  | leaf h x =>
    intro w eq
    cases w with
    | nil => simp at eq
    | cons b w =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .leaf h [b] (by simp)
  | @bin h u v x y _ _ left right =>
    intro w eq
    obtain ⟨b,c,hb,hc,rfl⟩ := splitMap (symb p) u v w eq
    rw [ma]
    exact .binary (left b hb) (right c hc)
  | @wide h u v mid e he _ _ ne _ left right middle =>
    intro w eq
    obtain ⟨b,t,hb,ht,rfl⟩ := splitMap (symb p) u (mid.flatten ++ v) w eq
    obtain ⟨m,c,hm,hc,rfl⟩ := splitMap (symb p) mid.flatten v t ht
    obtain ⟨ms,rfl,heq⟩ := splitBlocks (symb p) mid m hm
    rw [ma] at he
    have lo : Idempotent e.1 := idemOf (congrArg Prod.fst he)
    have hi : Idempotent e.2 := idemOf (congrArg Prod.snd he)
    have lb := left b hb
    have ser := (validGenerated s (generated lb)).1
    have keep : stabilize e = (Sharp e.1,e.2) := by
      classical
      rw [stabilize,ite_eq_left ser]
    rw [sa,keep]
    refine .wide lo hi lb (right c hc) ?_ ?_
    · intro hnil
      exact ne (by rw [← heq,hnil]; rfl)
    · intro r hr
      have mem : r.map (symb p) ∈ mid := by
        rw [← heq]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      exact middle _ mem r rfl

end Adapter

open Adapter in
theorem factorize {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}
    (s : System p qs d) (theoremFT : ∀ {S : Type} (a : FT.Alg S), FT.Bounded a) :
    Factorization p := by
  obtain ⟨a,ma,sa⟩ := algebra qs s.full
  obtain ⟨H,all⟩ := theoremFT a
  refine ⟨H,?_⟩
  intro w
  by_cases h : w = []
  · subst w
    exact ⟨_,_,RawTree.leaf H [] (by simp)⟩
  · obtain ⟨z,hz⟩ := all (w.map (symb p)) (by simpa using h)
    exact ⟨z.1,z.2,convert s a ma sa hz w rfl⟩

end LT

namespace LT
variable {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

/-- Every finite real stochastic system has bounded raw trees.
No no-leak condition is needed. -/
theorem factorizeSystem (s : System p qs d) : Factorization p :=
  factorize s FT.bounded

theorem leaktight_tests_closed (s : System p qs d) (leak : Leaktight p)
    (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ rep : M.Q → List A,
      (∀ w, M.run (rep (M.run w)) = M.run w) ∧
      ∀ w i (f : Test Q),
        mean (p w i) f.val qs - t < mean (p (rep (M.run w)) i) f.val qs ∧
        mean (p (rep (M.run w)) i) f.val qs < mean (p w i) f.val qs + t :=
  uniformTests s (certify s (factorizeSystem s) leak) t ht

theorem leaktight_matrix_closed (s : System p qs d) (leak : Leaktight p)
    (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ rep : M.Q → List A,
      (∀ w, M.run (rep (M.run w)) = M.run w) ∧
      ∀ w i j, p w i j - t < p (rep (M.run w)) i j ∧
        p (rep (M.run w)) i j < p w i j + t :=
  leaktight_matrix s (factorizeSystem s) leak t ht

theorem leaktight_regular_closed (s : System p qs d) (leak : Leaktight p)
    (i : Q) (accept : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    Separates (fun w => mean (p w i) (indicator accept).val qs) x y :=
  leaktight_regular s (factorizeSystem s) leak i accept x y hy
end LT


/-! ## Quantitative approximation of supports -/
namespace LT.Sem
open Graph Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

def Thick (p : Table A Q) (l : Rel Q) (w : List A) (b : ℝ) : Prop :=
  ∀ i j, l i j → b ≤ p w i j

def Thin (p : Table A Q) (l : Rel Q) (w : List A) (t : ℝ) : Prop :=
  ∀ i j, ¬ l i j → p w i j ≤ t

def Realizes (p : Table A Q) (l e : Rel Q) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ t : ℝ, 0 < t →
    ∃ w, Exact p w e ∧ Thick p l w b ∧ Thin p l w t
end LT.Sem

/-! ## Row bounds and concatenation -/
/-!
Rational estimates for the product of two approximating words.  Splitting
the error budget in half at each list cell avoids any use of real limits.
The intermediate lower bound b in closeRows need not be nonnegative.
-/
namespace LT.Sem
open Graph Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
variable {l e r f : Rel Q}

private theorem massBounds (xs : List Q) (a : Q → ℝ) (nn : ∀ i, 0 ≤ a i) :
    0 ≤ mass a xs ∧ ∀ i ∈ xs, a i ≤ mass a xs := by
  induction xs with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons j xs ih =>
    have hj := nn j
    obtain ⟨lo,hi⟩ := ih
    rw [mass]
    refine ⟨by grind,?_⟩
    intro i h
    rcases List.mem_cons.mp h with eq|tail
    · rw [eq]; grind
    · have := hi i tail
      grind

theorem cap (s : System p qs d) (w : List A) (i j : Q) : p w i j ≤ 1 := by
  have h := (massBounds qs (p w i) (s.nn w i)).2 j (s.full j)
  rwa [s.unitMass] at h

private theorem smallSum (xs : List Q) (t : ℝ) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ ∀ a : Q → ℝ, (∀ k, a k ≤ u) → mass a xs ≤ t := by
  induction xs generalizing t with
  | nil =>
    exact ⟨t,ht,fun _ _ => le_of_lt ht⟩
  | cons i xs ih =>
    obtain ⟨v,hv,sum⟩ := ih (t/2) (by grind)
    obtain ⟨u,hu,uv,ut⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ v ∧ u ≤ t/2 := by
      rcases (le_total _ _ : v ≤ t/2 ∨ t/2 ≤ v) with h|h
      · exact ⟨v,hv,le_rfl,h⟩
      · exact ⟨t/2,by grind,h,le_rfl⟩
    refine ⟨u,hu,?_⟩
    intro a ha
    have head := ha i
    have tail := sum a (fun k => le_trans (ha k) uv)
    rw [mass]
    grind

private theorem deficit (xs : List Q) (a g : Q → ℝ) (b : ℝ) :
    mass (fun k => a k * (b - g k)) xs = mass a xs * b - mean a g xs := by
  induction xs with
  | nil => simp only [mass,mean]; grind
  | cons i xs ih =>
    rw [mass,mass,mean,ih]
    grind

private theorem massProduct (xs : List Q) (a g : Q → ℝ) :
    mass (fun k => a k * g k) xs = mean a g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [mass,mean,ih]

theorem closeRows (s : System p qs d) (l : Rel Q) (t : ℝ) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ ∀ x y : List A, Thin p l x u → ∀ (i j : Q) (b : ℝ),
      b ≤ 1 → (∀ k, l i k → b ≤ p y k j) → b - t ≤ p (x ++ y) i j := by
  obtain ⟨u,hu,sum⟩ := smallSum qs t ht
  refine ⟨u,hu,?_⟩
  intro x y thin i j b hb good
  have h := sum (fun k => p x i k * (b - p y k j)) (by
    intro k
    have nx := s.nn x i k
    by_cases hk : l i k
    · have h0 := mul_le_mul_of_nonneg_left (show b - p y k j ≤ 0 by
        have := good k hk
        grind) nx
      grind
    · have h1 := mul_le_mul_of_nonneg_left (show b - p y k j ≤ 1 by
        have := s.nn y k j
        grind) nx
      rw [mul_one] at h1
      exact le_trans h1 (thin i k hk))
  rw [deficit qs (p x i) (fun k => p y k j) b,s.unitMass,one_mul] at h
  rw [s.prod]
  grind

theorem thinStep (s : System p qs d) (l r : Rel Q) (t : ℝ) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ ∀ x y : List A, Thin p l x u → Thin p r y u →
      Thin p (comp l r) (x ++ y) t := by
  obtain ⟨u,hu,sum⟩ := smallSum qs t ht
  refine ⟨u,hu,?_⟩
  intro x y hx hy i j bad
  rw [s.prod,← massProduct]
  apply sum
  intro k
  by_cases hk : l i k
  · have nk : ¬r k j := fun g => bad ⟨k,hk,g⟩
    have h := mul_le_mul_of_nonneg_right (cap s x i k) (s.nn y k j)
    rw [one_mul] at h
    exact le_trans h (hy k j nk)
  · have h := mul_le_mul_of_nonneg_left (cap s y k j) (s.nn x i k)
    rw [mul_one] at h
    exact le_trans h (hx i k hk)

theorem mulReal (s : System p qs d) (h : Realizes p l e) (g : Realizes p r f) :
    Realizes p (comp l r) (comp e f) := by
  obtain ⟨b,hb,cb,left⟩ := h
  obtain ⟨c,hc,cc,right⟩ := g
  have bc := mul_le_mul_of_nonneg_left cc (le_of_lt hb)
  rw [mul_one] at bc
  refine ⟨b*c,mul_pos hb hc,le_trans bc cb,?_⟩
  intro t ht
  obtain ⟨u,hu,small⟩ := thinStep s l r t ht
  obtain ⟨x,ex,tx,sx⟩ := left u hu
  obtain ⟨y,ey,ty,sy⟩ := right u hu
  refine ⟨x ++ y,exactProd s.toLaw ex ey,?_,small x y sx sy⟩
  rintro i j ⟨k,hik,hkj⟩
  have h1 := mul_le_mul_of_nonneg_right (tx i k hik) (le_of_lt hc)
  have h2 := mul_le_mul_of_nonneg_left (ty k j hkj) (s.nn x i k)
  exact le_trans (le_trans h1 h2) (onePath s.toLaw x y i k j)

theorem leafReal (s : System p qs d) (w : List A) (hw : w.length ≤ 1) :
    Realizes p (supp p w) (supp p w) := by
  refine ⟨d,s.pos,s.small,?_⟩
  intro t ht
  refine ⟨w,fun _ _ => Iff.rfl,s.leaf w hw,?_⟩
  intro i j h
  change ¬0 < p w i j at h
  grind

end LT.Sem

/-! ## Stabilization with arbitrary precision -/
namespace LT.Sem
open Graph Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
variable {l e : Rel Q}

private theorem shrink {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ z : ℝ, 0 < z ∧ z ≤ u ∧ z ≤ v := by
  by_cases h : u ≤ v
  · exact ⟨u,hu,le_rfl,h⟩
  · exact ⟨v,hv,by grind,le_rfl⟩

theorem thinMono {w : List A} {u v : ℝ} (x : Thin p l w u) (uv : u ≤ v) :
    Thin p l w v := fun i j h => le_trans (x i j h) uv

private theorem becomesRecurrent (il : Idempotent l) {i j : Q}
    (hi : Recurrent l i) (ij : l i j) : Recurrent l j := by
  intro k h
  exact il.transitive (hi _ (il.transitive ij h)) ij

private theorem transientStep (s : System p qs d) (ser : Serial l) (il : Idempotent l)
    {x y : List A} {b t c : ℝ} (hb : 0 < b) (xx : Thick p l x b) (yy : Thin p l y t)
    (i j : Q) (nj : ¬ Recurrent l j) (up : ∀ k, p y k j ≤ c + t) :
    p (x ++ y) i j ≤ (1-b)*c + t := by
  obtain ⟨k,ik,kr⟩ := reach ser il.transitive qs s.full i
  have miss : ¬ l k j := fun h => nj (becomesRecurrent il kr h)
  have small := mul_le_mul_of_nonneg_left (yy k j miss) (le_of_lt hb)
  have bound := biasedCeiling (p := p x i) (f := fun z => p y z j)
    qs (s.nn x i) (c+t) (fun z _ => up z) k (s.full k) b hb (xx i k ik)
  rw [s.unitMass] at bound
  rw [s.prod]
  grind

/-- Arbitrary finite iteration, with the error chosen *before* its factors.
The high support never changes. Inside a recurrent row the original floor
is retained up to the tolerance. Transient columns lose mass geometrically. -/
theorem iterateRows (s : System p qs d) (ser : Serial l) (il : Idempotent l)
    (ie : Idempotent e) {b : ℝ} (hb : 0 < b) (small : b ≤ 1)
    (pick : ∀ t : ℝ, 0 < t → ∃ w, Exact p w e ∧ Thick p l w b ∧ Thin p l w t)
    (n : Nat) (t : ℝ) (ht : 0 < t) :
    ∃ y, Exact p y e ∧ Thin p l y t ∧
      (∀ i j, Recurrent l i → l i j → b-t ≤ p y i j) ∧
      (∀ i j, ¬ Recurrent l j → p y i j ≤ rate (1-b) n + t) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨w,exactW,low,off⟩ := pick t ht
    refine ⟨w,exactW,off,?_,?_⟩
    · intro i j _ ij
      exact le_trans (by grind) (low i j ij)
    · intro i j _
      rw [rate]
      exact le_trans (cap s w i j) (by grind)
  | succ n ih =>
    have half : 0 < t/2 := by grind
    obtain ⟨u,hu,join⟩ := thinStep s l l t ht
    obtain ⟨v,hv,close⟩ := closeRows s l (t/2) half
    obtain ⟨z,hz,zu,zv⟩ := shrink hu hv
    obtain ⟨x,xe,xl,xo⟩ := pick z hz
    obtain ⟨r,hr,ru,rt⟩ := shrink hu half
    obtain ⟨y,ye,yo,yl,yt⟩ := ih r hr
    refine ⟨x ++ y, exactTwice s.toLaw ie xe ye,?_,?_,?_⟩
    · have tmp := join x y (thinMono xo zu) (thinMono yo ru)
      exact fun i j bad => tmp i j (fun k => bad ((il i j).mpr k))
    · intro i j ri ij
      have aux := close x y (thinMono xo zv) i j (b-r) (by grind) (by
        intro k ik
        exact yl k j (becomesRecurrent il ri ik) (il.transitive (ri k ik) ij))
      exact le_trans (by grind) aux
    · intro i j nj
      have aux := transientStep s ser il hb xl yo i j nj
        (c := rate (1-b) n) (fun z => yt z j nj)
      rw [rate]
      exact le_trans aux (by grind)

theorem sharpReal (s : System p qs d) (ser : Serial l) (il : Idempotent l)
    (ie : Idempotent e) (h : Realizes p l e) : Realizes p (Sharp l) e := by
  obtain ⟨b,hb,small,pick⟩ := h
  have half : 0 < b/2 := by grind
  have hpos := mul_pos hb half
  have hcap := mul_le_mul_of_nonneg_left (by grind : b/2 ≤ 1) (le_of_lt hb)
  refine ⟨b*(b/2),hpos,by grind,?_⟩
  intro t ht
  obtain ⟨n,_,dec⟩ := geometric (r := 1-b) (by grind) (by grind) t ht
  obtain ⟨u,hu,join⟩ := thinStep s l l t ht
  obtain ⟨v,hv,vu,vb⟩ := shrink hu half
  obtain ⟨z,hz,zv,zt⟩ := shrink hv (by grind : 0 < t/2)
  obtain ⟨x,xe,xl,xo⟩ := pick u hu
  obtain ⟨y,ye,yo,yl,yt⟩ := iterateRows s ser il ie hb small pick n z hz
  refine ⟨x ++ y,exactTwice s.toLaw ie xe ye,?_,?_⟩
  · intro i j ij
    obtain ⟨k,jk⟩ := ser j
    have jj := il.transitive jk (ij.2 k jk)
    have b2 : b/2 ≤ p y j j := le_trans (by grind) (yl j j ij.2 jj)
    exact le_trans (mul_le_mul_of_nonneg_left b2 (le_of_lt hb))
      (le_trans (mul_le_mul_of_nonneg_right (xl i j ij.1) (s.nn y j j))
        (onePath s.toLaw x y i j j))
  · intro i j bad
    by_cases ij : l i j
    · have nj : ¬ Recurrent l j := fun r => bad ⟨ij,r⟩
      have aux := rowCeiling (p := p x i) (f := fun k => p y k j) qs (s.nn x i)
        (rate (1-b) n + z) (fun k _ => yt k j nj)
      rw [s.unitMass] at aux
      rw [s.prod]
      grind
    · exact join x y xo (thinMono yo (le_trans zv vu)) i j
        (fun h => ij ((il i j).mpr h))

theorem realizesGenerated (s : System p qs d) (g : Generated p l e) :
    Realizes p l e := by
  induction g with
  | gen w hw => exact leafReal s w hw
  | mul _ _ f g => exact mulReal s f g
  | stabilize old il ie ih => exact sharpReal s (validGenerated s old).1 il ie ih

end LT.Sem

/-! ## Compactness for finite lists of real coordinates -/
namespace LT.Sem

-- A bounded increasing real sequence is Cauchy. A failure at tolerance t
-- would let us extract arbitrarily many disjoint increments of size t.
private theorem incCauchy (x : Nat → ℝ)
    (box : ∀ n, 0 ≤ x n ∧ x n ≤ 1)
    (mono : ∀ n m, n ≤ m → x n ≤ x m) (t : ℝ) (ht : 0 < t) :
    ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → x n - x m < t := by
  apply Classical.byContradiction
  intro bad
  have jump (N : Nat) : ∃ n, x N + t ≤ x n := by
    apply Classical.byContradiction
    intro fail
    apply bad
    refine ⟨N, ?_⟩
    intro n m _ hm
    have h : ¬ x N + t ≤ x n := fun h => fail ⟨n,h⟩
    have h' := mono N m hm
    grind
  have large (k : Nat) : ∃ n, (k : ℝ) * t ≤ x n := by
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      have h := (box 0).1
      grind
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := jump n
      exact ⟨m, by grind⟩
  obtain ⟨z,h3⟩ := exists_nat_ge (2/t)








  have h4 := mul_le_mul_of_nonneg_right h3 (by grind : 0 ≤ t)
  rw [div_mul_cancel₀ _ (by grind : t ≠ 0)] at h4
  obtain ⟨n, hn⟩ := large z
  have hn' := (box n).2
  grind

-- If there are cofinally many tail maxima, follow them downwards.
-- Otherwise, after some index every term has a larger successor.
private theorem pickMono (x : Nat → ℝ) :
    ∃ g : Nat → Nat, (∀ n, n ≤ g n) ∧
    ((∀ n m, n ≤ m → x (g n) ≤ x (g m)) ∨
     (∀ n m, n ≤ m → x (g m) ≤ x (g n))) := by
  classical
  let peak := fun n => ∀ m, n ≤ m → x m ≤ x n
  by_cases many : ∀ N, ∃ n, N ≤ n ∧ peak n
  · let next := fun N => Classical.choose (many N)
    have spec (N) : N ≤ next N ∧ peak (next N) := Classical.choose_spec (many N)
    let g : Nat → Nat := Nat.rec (next 0) (fun _ prev => next (prev+1))
    have step (n : Nat) : g n + 1 ≤ g (n+1) := (spec (g n + 1)).1
    have good (n : Nat) : peak (g n) := by
      cases n with
      | zero => exact (spec 0).2
      | succ n => exact (spec (g n + 1)).2
    refine ⟨g, ?_, Or.inr ?_⟩
    · intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (step n)
    · intro n m h
      apply good n
      induction h with
      | refl => exact Nat.le_refl _
      | step h ih => exact Nat.le_trans ih (Nat.le_of_succ_le (step _))
  · have ex : ∃ N, ¬ ∃ n, N ≤ n ∧ peak n := by
      apply Classical.byContradiction
      intro h
      exact many fun N => Classical.byContradiction fun hh => h ⟨N,hh⟩
    obtain ⟨N, stop⟩ := ex
    have avail (n : Nat) : ∃ m, n + 1 ≤ m ∧ (N ≤ n → x n ≤ x m) := by
      by_cases hn : N ≤ n
      · apply Classical.byContradiction
        intro h
        apply stop
        refine ⟨n, hn, ?_⟩
        intro m hm
        by_cases he : n = m
        · subst m
          grind
        · have hf : ¬ x n ≤ x m := fun hx => h ⟨m, by omega, fun _ => hx⟩
          grind
      · exact ⟨n+1, Nat.le_refl _, fun h => False.elim (hn h)⟩
    let next := fun n => Classical.choose (avail n)
    have spec (n) : n + 1 ≤ next n ∧ (N ≤ n → x n ≤ x (next n)) :=
      Classical.choose_spec (avail n)
    let g : Nat → Nat := Nat.rec N (fun _ prev => next prev)
    have lower (n : Nat) : N + n ≤ g n := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (spec (g n)).1
    refine ⟨g, fun n => by have := lower n; omega, Or.inl ?_⟩
    intro n m h
    induction h with
    | refl => grind
    | @step m h ih =>
      have := lower m
      exact le_trans ih ((spec (g m)).2 (by omega))

private theorem compactOne (x : Nat → ℝ) (box : ∀ n, 0 ≤ x n ∧ x n ≤ 1) :
    ∃ g : Nat → Nat, (∀ n, n ≤ g n) ∧
      ∀ t : ℝ, 0 < t → ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → x (g n) - x (g m) < t := by
  obtain ⟨g, hg, h | h⟩ := pickMono x
  · exact ⟨g, hg, incCauchy (fun n => x (g n)) (fun n => box (g n)) h⟩
  · let y := fun n => 1 - x (g n)
    have by' (n : Nat) : 0 ≤ y n ∧ y n ≤ 1 := by
      have := box (g n)
      unfold y
      grind
    have hy (n m : Nat) (le : n ≤ m) : y n ≤ y m := by
      have := h n m le
      unfold y
      grind
    refine ⟨g, hg, ?_⟩
    intro t ht
    obtain ⟨N, hN⟩ := incCauchy y by' hy t ht
    refine ⟨N, ?_⟩
    intro n m hn hm
    have := hN m n hm hn
    unfold y at this
    grind

private theorem compactOn {I : Type} (is : List I) (f : Nat → I → ℝ)
    (box : ∀ n i, 0 ≤ f n i ∧ f n i ≤ 1) :
    ∃ g : Nat → Nat, (∀ n, n ≤ g n) ∧ ∀ i, i ∈ is → ∀ t : ℝ, 0 < t →
      ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → f (g n) i - f (g m) i < t := by
  induction is with
  | nil => exact ⟨id, fun n => Nat.le_refl n, by simp⟩
  | cons j js ih =>
    obtain ⟨g, hg, cg⟩ := ih
    obtain ⟨k, hk, ck⟩ := compactOne (fun n => f (g n) j) (fun n => box (g n) j)
    refine ⟨fun n => g (k n), fun n => Nat.le_trans (hk n) (hg (k n)), ?_⟩
    intro i hi t ht
    rcases List.mem_cons.mp hi with rfl | rest
    · exact ck t ht
    · obtain ⟨N, hN⟩ := cg i rest t ht
      exact ⟨N, fun n m hn hm =>
        hN (k n) (k m) (Nat.le_trans hn (hk n)) (Nat.le_trans hm (hk m))⟩

theorem compact {I : Type} (is : List I) (full : ∀ i, i ∈ is)
    (f : Nat → I → ℝ) (box : ∀ n i, 0 ≤ f n i ∧ f n i ≤ 1) :
    ∃ g : Nat → Nat, (∀ n, n ≤ g n) ∧ ∀ i (t : ℝ), 0 < t →
      ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → f (g n) i - f (g m) i < t := by
  obtain ⟨g, hg, cg⟩ := compactOn is f box
  exact ⟨g, hg, fun i => cg i (full i)⟩

end LT.Sem

/-! ## Semantic leakage and reification -/
namespace LT.Sem
open Graph Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
variable {l e : Rel Q}

/-- Convergence in the real field.
All time indices in the tail may be exchanged, giving the absolute error. -/
def EntryCauchy (x : Nat → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → x n - x m < t

/-- For a nonnegative sequence, this is convergence to zero. -/
def TendsZero (x : Nat → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ N : Nat, ∀ n : Nat, N ≤ n → x n < t

def PosLimit (x : Nat → ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → b ≤ x n

theorem disjoint {x : Nat → ℝ} (hp : PosLimit x) (hz : TendsZero x) : False := by
  obtain ⟨b,hb,N,hN⟩ := hp
  obtain ⟨K,hK⟩ := hz b hb
  have u := hN (N+K) (by omega)
  have v := hK (N+K) (by omega)
  grind

theorem zeroOfNotPos {x : Nat → ℝ} (c : EntryCauchy x) (h : ¬ PosLimit x) :
    TendsZero x := by
  intro t ht
  have small : 0 < t/2 := by grind
  obtain ⟨N,hN⟩ := c (t/2) small
  refine ⟨N,?_⟩
  intro n hn
  apply Classical.byContradiction
  intro bad
  apply h
  refine ⟨t/2,small,N,?_⟩
  intro m hm
  have := hN n m hn hm
  grind

def coord (p : Table A Q) (w : Nat → List A) (i j : Q) (n : Nat) : ℝ := p (w n) i j
def Converges (p : Table A Q) (w : Nat → List A) : Prop :=
  ∀ i j, EntryCauchy (coord p w i j)
def limitSupport (p : Table A Q) (w : Nat → List A) : Rel Q :=
  fun i j => PosLimit (coord p w i j)

/-- FGKO 3.4, with qualitative idempotence (Def. 1.6) and recurrence
in an idempotent support (Lemma 1.7). Supports may vary with n. -/
def Leak (p : Table A Q) (w : Nat → List A) : Prop :=
  (∀ n, Idempotent (supp p (w n))) ∧ Converges p w ∧ Idempotent (limitSupport p w) ∧
  ∃ i j, Recurrent (limitSupport p w) i ∧ Recurrent (limitSupport p w) j ∧
    TendsZero (coord p w i j) ∧ ∀ n, 0 < p (w n) i j

def SemanticLeaktight (p : Table A Q) : Prop :=
  ∀ w : Nat → List A, ¬ Leak p w

private theorem halfPos (n : Nat) : 0 < rate (1/2) n := by
  induction n with
  | zero => rw [rate]; norm_num
  | succ n ih => rw [rate]; exact mul_pos (by grind) ih

private theorem halfDown (i j : Nat) (le : i ≤ j) : rate (1/2) j ≤ rate (1/2) i := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]

  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]

    have u := ih (by omega)
    have v := halfPos j
    rw [rate]
    grind

private theorem halfLimit : TendsZero (rate (1/2)) := by
  intro t ht
  obtain ⟨N,_,bd⟩ := geometric (r := 1/2) (by grind) (by grind) t ht
  refine ⟨N,?_⟩
  intro n hn
  have u := halfDown N n hn
  grind

private theorem pairs (qs : List Q) (full : ∀ i, i ∈ qs) :
    ∃ xs : List (Q × Q), ∀ z, z ∈ xs :=
  ⟨qs.flatMap (fun i => qs.map (fun j => (i,j))),fun z =>
     List.mem_flatMap.mpr ⟨z.1,full _,List.mem_map.mpr ⟨z.2,full _,rfl⟩⟩⟩

/-- FGKO Lemma 3.8. Reify both relations, retaining the exact upper
support at every index.  -/
theorem reify (s : System p qs d) (gen : Generated p l e) :
    ∃ w : Nat → List A, Converges p w ∧ limitSupport p w = l ∧
      ∀ n, supp p (w n) = e := by
  obtain ⟨b,hb,_,pick⟩ := realizesGenerated s gen
  have seq (n : Nat) := pick _ (halfPos n)
  let u := fun n => Classical.choose (seq n)
  have ok (n : Nat) : Exact p (u n) e ∧ Thick p l (u n) b ∧ Thin p l (u n) (rate (1/2) n) :=
    Classical.choose_spec (seq n)
  obtain ⟨xs,full⟩ := pairs qs s.full
  obtain ⟨g,large,cg⟩ := compact xs full (fun n z => p (u n) z.1 z.2)
    (fun n z => ⟨s.nn _ _ _,cap s _ _ _⟩)
  refine ⟨fun n => u (g n),fun i j => cg (i,j),?_,?_⟩
  · funext i j
    apply propext
    constructor
    · intro pos
      apply Classical.byContradiction
      intro bad
      apply disjoint pos
      intro t ht
      obtain ⟨N,hN⟩ := halfLimit t ht
      refine ⟨N,?_⟩
      intro n hn
      have m := hN (g n) (Nat.le_trans hn (large n))
      have z := (ok (g n)).2.2 i j bad
      change p (u (g n)) i j < t
      grind
    · intro edge
      exact ⟨b,hb,0,fun n _ => (ok (g n)).2.1 i j edge⟩
  · intro n
    exact funext fun i => funext fun j => propext ((ok (g n)).1 i j).symm

/-- The direction of FGKO 4.1 needed for the main approximation theorem. -/
theorem toAlgebraic (s : System p qs d) (safe : SemanticLeaktight p) :
    Leaktight p := by
  intro low high gen il ie i j ri rj hij
  obtain ⟨w,conv,lim,hi⟩ := reify s gen
  apply Classical.byContradiction
  intro bad
  apply safe w
  refine ⟨fun n => by rw [hi]; exact ie,conv,by rw [lim]; exact il,
    i,j,by rw [lim]; exact ri,by rw [lim]; exact rj,?_,?_⟩
  · apply zeroOfNotPos (conv i j)
    change ¬ limitSupport p w i j
    rw [lim]
    exact bad
  · intro n
    change supp p (w n) i j
    rw [hi]
    exact hij

end LT.Sem

/-! ## Transport of algebraic witnesses -/
/-! ## Transfer from generated pairs to intermediate idempotent relations -/

namespace LT
open Graph
variable {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

namespace PowerBridge

private theorem collision {S : Type} (xs : List S) (f : Nat → S)
    (cover : ∀ i, f i ∈ xs) : ∃ i j, i < j ∧ f i = f j := by
  induction xs generalizing f with
  | nil =>
    have h := cover 0
    simp at h
  | cons a xs ih =>
    by_cases hit : ∃ i, f i = a
    · obtain ⟨i,hi⟩ := hit
      by_cases again : ∃ j, i < j ∧ f j = a
      · obtain ⟨j,hij,hj⟩ := again
        exact ⟨i,j,hij,hi.trans hj.symm⟩
      · have tail : ∀ n, f (i+1+n) ∈ xs := by
          intro n
          rcases List.mem_cons.mp (cover (i+1+n)) with h|h
          · exact False.elim (again ⟨i+1+n,by omega,h⟩)
          · exact h
        obtain ⟨m,n,mn,eq⟩ := ih (fun n => f (i+1+n)) tail
        exact ⟨i+1+m,i+1+n,by omega,eq⟩
    · apply ih f
      intro n
      rcases List.mem_cons.mp (cover n) with h|h
      · exact False.elim (hit ⟨n,h⟩)
      · exact h

noncomputable def power (l : Rel Q) : Nat → Rel Q
  | 0 => Eq
  | n+1 => Lower.comp (power l n) l

theorem powerAdd (l : Rel Q) (n m : Nat) :
    power l (n+m) = Lower.comp (power l n) (power l m) := by
  induction m with
  | zero => exact (Adapter.rightRel (power l n)).symm
  | succ m ih =>
    change Lower.comp (power l (n+m)) l = Lower.comp (power l n) (Lower.comp (power l m) l)
    rw [ih,Adapter.assocRel]

/-- Any Boolean relation on a listed type admits an idempotent positive power.
Starting at a collision i < j, take (i+1)(j-i), a multiple of the period
strictly beyond the preperiod. -/
theorem idempotentPower (xs : List Q) (full : ∀ i, i ∈ xs) (l : Rel Q) :
    ∃ n : Nat, Idempotent (power l (n+1)) := by
  obtain ⟨rs,hrs⟩ := Adapter.relationsListed xs full
  obtain ⟨i,j,hij,eq⟩ := collision rs (fun n => (power l n,l)) (fun _ => hrs _)
  let t := j-i
  have pos : 0 < t := by unfold t; omega
  have h : power l (i+t) = power l i := by
    rw [show i+t = j by unfold t; omega]
    exact congrArg Prod.fst eq.symm
  have step : ∀ n, i ≤ n → power l (n+t) = power l n := by
    intro n hn
    let b := n-i
    have hn' : n = i+b := by unfold b; omega
    have ht : n+t = (i+t)+b := by omega
    rw [ht,powerAdd,h,← powerAdd,← hn']
  let k := (i+1)*t
  have hk : i+1 ≤ k := calc
    i+1 = (i+1)*1 := (Nat.mul_one _).symm
    _ ≤ k := Nat.mul_le_mul_left _ pos
  have stable : ∀ b, power l (k+b*t) = power l k := by
    intro b
    induction b with
    | zero => rw [Nat.zero_mul,Nat.add_zero]
    | succ b ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (step (k+b*t) (by omega)).trans ih
  refine ⟨k-1,?_⟩
  rw [show k-1+1 = k by omega]
  exact Adapter.idemOf ((powerAdd l k k).symm.trans (stable (i+1)))

theorem generatedPower {l m e : Rel Q} (g : Generated p l e)
    (lm : ∀ i j, l i j → m i j) (im : Idempotent m) (ie : Idempotent e)
    (n : Nat) :
    Generated p (power l (n+1)) e ∧ (∀ i j, power l (n+1) i j → m i j) := by
  induction n with
  | zero =>
    have one : power l (0+1) = l := Adapter.leftRel l
    rw [one]
    exact ⟨g,lm⟩
  | succ n ih =>
    have high : Lower.comp e e = e :=
      funext fun i => funext fun j => propext (ie i j).symm
    have gg := Generated.mul ih.1 g
    rw [high] at gg
    constructor
    · exact gg
    · intro i j h
      change Lower.comp (power l (n+1)) l i j at h
      obtain ⟨k,h1,h2⟩ := h
      exact im.transitive (ih.2 i k h1) (lm k j h2)

end PowerBridge

/-- A generated lower relation may be enlarged up to its upper relation
without introducing a leak, provided the enlarged and upper relations are
both idempotent. The intermediate pair need not be generated. -/
theorem leakTransfer (s : System p qs d) (lt : Leaktight p) {l m e : Rel Q}
    (g : Generated p l e) (lm : ∀ i j, l i j → m i j)
    (me : ∀ i j, m i j → e i j) (im : Idempotent m) (ie : Idempotent e) :
    NoLeak m e := by
  obtain ⟨n,iv⟩ := PowerBridge.idempotentPower qs s.full l
  obtain ⟨gv,vm⟩ := PowerBridge.generatedPower g lm im ie n
  have tot := (validGenerated s gv).1
  intro r q hr hq erq
  obtain ⟨u,hru,hu⟩ := reach tot iv.transitive qs s.full r
  obtain ⟨t,hqt,ht⟩ := reach tot iv.transitive qs s.full q
  have mru := vm r u hru
  have mqt := vm q t hqt
  have eut := ie.transitive (me u r (hr u mru)) (ie.transitive erq (me q t mqt))
  have vut := lt _ _ gv iv ie hu ht eut
  exact im.transitive mru (im.transitive (vm u t vut) (hq t mqt))

end LT

/-! ## The converse and the final statements -/
namespace LT.Sem
open Graph Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
variable {l e : Rel Q}

/-- A single cutoff works for every coordinate in a finite list. -/
private theorem together {I : Type} (xs : List I) (P : I → Nat → Prop)
    (each : ∀ i, ∃ N : Nat, ∀ n : Nat, N ≤ n → P i n) :
    ∃ N : Nat, ∀ i, i ∈ xs → ∀ n : Nat, N ≤ n → P i n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨K,hK⟩ := each x
    refine ⟨N+K,?_⟩
    intro i hi n hn
    rcases List.mem_cons.mp hi with rfl|mem
    · exact hK n (by omega)
    · exact hN i mem n (by omega)

/-- All sufficiently late words have support containing the limit support.
Every entry above a fixed positive floor lies in the limit support as well. -/
theorem sandwich (s : System p qs d) {w : Nat → List A} (c : Converges p w)
    (δ : ℝ) (pos : 0 < δ) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ i j,
      (δ ≤ p (w n) i j → limitSupport p w i j) ∧
      (limitSupport p w i j → supp p (w n) i j) := by
  let P := fun (z : Q × Q) (n : Nat) =>
    (δ ≤ p (w n) z.1 z.2 → limitSupport p w z.1 z.2) ∧
    (limitSupport p w z.1 z.2 → supp p (w n) z.1 z.2)
  have each : ∀ z, ∃ N : Nat, ∀ n : Nat, N ≤ n → P z n := by
    rintro ⟨i,j⟩
    by_cases edge : limitSupport p w i j
    · have copy := edge
      obtain ⟨b,hb,N,hN⟩ := copy
      exact ⟨N,fun n hn => ⟨fun _ => edge,fun _ => Std.lt_of_lt_of_le hb (hN n hn)⟩⟩
    · obtain ⟨N,hN⟩ := zeroOfNotPos (c i j) edge δ pos
      refine ⟨N,?_⟩
      intro n hn
      have lt : p (w n) i j < δ := hN n hn
      have notge : ¬ δ ≤ p (w n) i j := by grind
      exact ⟨fun ge => False.elim (notge ge),fun h => False.elim (edge h)⟩
  obtain ⟨xs,full⟩ := pairs qs s.full
  obtain ⟨N,hN⟩ := together xs P each
  exact ⟨N,fun n hn i j => hN (i,j) (full _) n hn⟩

theorem toSemantic (s : System p qs d) (lt : Leaktight p) :
    SemanticLeaktight p := by
  intro w leak
  obtain ⟨hi,c,im,i,j,ri,rj,zero,always⟩ := leak
  obtain ⟨H,trees⟩ := factorizeSystem s
  obtain ⟨n,hn⟩ := sandwich s c (floorAt d H) (bounds s.pos s.small H).1
  obtain ⟨low,high,raw⟩ := trees (w n)
  obtain ⟨gen,cert⟩ := labelRaw s lt raw
  obtain ⟨ex,thick⟩ := lowerBound s.toLaw cert
  have eq : high = supp p (w n) := funext fun x => funext fun y => propext (ex x y)
  rw [eq] at gen
  have bridge := leakTransfer s lt gen
    (fun x y h => (hn n (Nat.le_refl n) x y).1 (thick x y h))
    (fun x y => (hn n (Nat.le_refl n) x y).2) im (hi n)
  exact disjoint (bridge ri rj (always n)) zero

/-- FGKO 4.1, for finite real stochastic word morphisms. -/
theorem characterization (s : System p qs d) :
    SemanticLeaktight p ↔ Leaktight p :=
  ⟨toAlgebraic s,toSemantic s⟩

theorem semantic_tests (s : System p qs d) (safe : SemanticLeaktight p)
    (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ rep : M.Q → List A,
      (∀ w, M.run (rep (M.run w)) = M.run w) ∧
      ∀ w i (f : Test Q),
        mean (p w i) f.val qs - t < mean (p (rep (M.run w)) i) f.val qs ∧
        mean (p (rep (M.run w)) i) f.val qs < mean (p w i) f.val qs + t :=
  leaktight_tests_closed s (toAlgebraic s safe) t ht

theorem semantic_matrix (s : System p qs d) (safe : SemanticLeaktight p)
    (t : ℝ) (ht : 0 < t) :
    ∃ M : Machine A, ∃ rep : M.Q → List A,
      (∀ w, M.run (rep (M.run w)) = M.run w) ∧
      ∀ w i j, p w i j - t < p (rep (M.run w)) i j ∧
        p (rep (M.run w)) i j < p w i j + t :=
  leaktight_matrix_closed s (toAlgebraic s safe) t ht

theorem semantic_regular (s : System p qs d) (safe : SemanticLeaktight p)
    (i : Q) (accept : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    Separates (fun w => mean (p w i) (indicator accept).val qs) x y :=
  leaktight_regular_closed s (toAlgebraic s safe) i accept x y hy
end LT.Sem

/-! ## Checking qualitative idempotence on doubled words -/
namespace LT.Sem
open Graph Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
variable {l e : Rel Q}

/-- Qualitative idempotence is precisely the equality of the supports
of reading a word once and twice. No numerical matrix equality is used. -/
theorem wordIdemIff (s : System p qs d) (x : List A) :
    Idempotent (supp p x) ↔
      ∀ i j, (0 < p x i j ↔ 0 < p (x ++ x) i j) := by
  have ex : Exact p x (supp p x) := fun _ _ => Iff.rfl
  have eq := exactProd s.toLaw ex ex
  constructor
  · exact fun h i j => (h i j).trans (eq i j)
  · exact fun h i j => (h i j).trans (eq i j).symm

/-- The support of the limiting square can be read using positive
eventual floors on the actual doubled words. -/
theorem squareSupport (s : System p qs d) {w : Nat → List A}
    (c : Converges p w) (i j : Q) :
    limitSupport p (fun n => w n ++ w n) i j ↔
      comp (limitSupport p w) (limitSupport p w) i j := by
  constructor
  · rintro ⟨b,hb,N,hN⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,hu,step⟩ := thinStep s (limitSupport p w) (limitSupport p w)
      (b/2) (by grind)
    obtain ⟨K,late⟩ := sandwich s c u hu
    let n := N+K
    have thin : Thin p (limitSupport p w) (w n) u := by
      intro r t miss
      have notge : ¬ u ≤ p (w n) r t := fun high =>
        miss ((late n (by unfold n; omega) r t).1 high)
      grind
    have low : b ≤ p (w n ++ w n) i j := hN n (by unfold n; omega)
    have up := step _ _ thin thin i j bad
    grind
  · rintro ⟨k,⟨b,hb,N,f⟩,⟨z,hz,K,g⟩⟩
    refine ⟨b*z,mul_pos hb hz,N+K,?_⟩
    intro n hn
    have left : b ≤ p (w n) i k := f n (by omega)
    have right : z ≤ p (w n) k j := g n (by omega)
    exact le_trans (mul_le_mul_of_nonneg_right left (le_of_lt hz))
      (le_trans (mul_le_mul_of_nonneg_left right (s.nn (w n) i k))
        (onePath s.toLaw (w n) (w n) i k j))

theorem limitIdemIff (s : System p qs d) {w : Nat → List A} (c : Converges p w) :
    Idempotent (limitSupport p w) ↔
      ∀ i j, (PosLimit (fun n => p (w n) i j) ↔
        PosLimit (fun n => p (w n ++ w n) i j)) :=
  ⟨fun h i j => (h i j).trans (squareSupport s c i j).symm,
   fun h i j => (h i j).trans (squareSupport s c i j)⟩

end LT.Sem


/-! ## Output machines and repeated words -/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
noncomputable def blocks (x : List A) : Nat → List A
  | 0 => []
  | n+1 => x ++ blocks x n

/-- An arbitrary real output table, with all coordinates read from one state. -/
def MatrixApprox (p : Table A Q) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ M : Machine A, ∃ out : M.Q → Q → Q → ℝ,
    ∀ w i j, p w i j - t < out (M.run w) i j ∧ out (M.run w) i j < p w i j + t

end LT.Inv

/-! ## A uniform finite window -/
/-!
The short-power window. The base word is chosen once, after the whole
window length has been fixed. Thinness is propagated by a uniform induction.
The return bound uses only the last block and a thin prefix.
-/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

private theorem shrinkShort {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  rcases (le_total _ _ : a ≤ b ∨ b ≤ a) with h | h
  · exact ⟨a,ha,le_rfl,h⟩
  · exact ⟨b,hb,h,le_rfl⟩

private theorem blockSnoc (w : List A) (n : Nat) :
    blocks w (n+1) = blocks w n ++ w := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    calc
      blocks w (n+1+1) = w ++ blocks w (n+1) := rfl
      _ = w ++ (blocks w n ++ w) := congrArg (fun v => w ++ v) ih
      _ = blocks w (n+1) ++ w := (List.append_assoc w (blocks w n) w).symm

private theorem uniformThin (s : System p qs d) {l : Rel Q} (il : Idempotent l)
    (K : Nat) (t : ℝ) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ ∀ w : List A, Thin p l w u →
      ∀ n : Nat, 0 < n → n ≤ K → Thin p l (blocks w n) t := by
  induction K generalizing t with
  | zero =>
    refine ⟨t,ht,?_⟩
    intro w _ n hn h0
    omega
  | succ K ih =>
    obtain ⟨v,hv,step⟩ := thinStep s l l t ht
    obtain ⟨z,hz,recur⟩ := ih v hv
    obtain ⟨a,ha,av,az⟩ := shrinkShort hv hz
    obtain ⟨u,hu,ua,ut⟩ := shrinkShort ha ht
    refine ⟨u,hu,?_⟩
    intro w hw n hn hk
    have raise (b : ℝ) (ub : u ≤ b) : Thin p l w b :=
      fun i j h => le_trans (hw i j h) ub
    cases n with
    | zero => omega
    | succ n =>
      by_cases h : n = 0
      · subst n
        simpa [blocks] using raise t ut
      · have tail := recur w (raise z (le_trans ua az)) n (by omega) (by omega)
        have all := step w (blocks w n) (raise v (le_trans ua av)) tail
        intro i j bad
        exact all i j (fun edge => bad ((il i j).mpr edge))

theorem shortPower (s : System p qs d) {l e : Rel Q} (g : Generated p l e)
    (il : Idempotent l) {r q : Q} (hr : Recurrent l r) (hq : Recurrent l q)
    (bad : ¬ l r q) :
    ∃ b : ℝ, 0 < b ∧ ∀ K : Nat, ∃ w : List A, Exact p w e ∧
      ∀ n : Nat, 0 < n → n ≤ K → b ≤ p (blocks w n) r r ∧ p (blocks w n) q r ≤ b/4 := by
  obtain ⟨B,hB,cB,pick⟩ := realizesGenerated s g
  have half : 0 < B/2 := by grind
  obtain ⟨k,rk⟩ := (validGenerated s g).1 r
  have rr : l r r := il.transitive rk (hr k rk)
  have qr : ¬ l q r := fun h => bad (hq r h)
  obtain ⟨v,hv,close⟩ := closeRows s l (B/2) half
  obtain ⟨t,ht,tv,te⟩ := shrinkShort hv (by grind : 0 < B/2/4)
  refine ⟨B/2,half,?_⟩
  intro K
  obtain ⟨u,hu,control⟩ := uniformThin s il K t ht
  obtain ⟨w,ex,thick,thin⟩ := pick u hu
  have all := control w thin
  refine ⟨w,ex,?_⟩
  intro n hn hk
  refine ⟨?_,le_trans (all n hn hk q r qr) te⟩
  cases n with
  | zero => omega
  | succ n =>
    by_cases h : n = 0
    · subst n
      have base : B/2 ≤ p w r r := le_trans (by grind) (thick r r rr)
      simpa [blocks] using base
    · have prev : Thin p l (blocks w n) v :=
        fun i j h' => le_trans (all n (by omega) (by omega) i j h') tv
      have lower := close (blocks w n) w prev r r B cB (fun j hj => thick j r (hr j hj))
      rw [blockSnoc]
      exact le_trans (by grind) lower

end LT.Inv

/-! ## Collapse of a one-sided row difference -/
/-! ## Long powers of one word with idempotent support -/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
variable {e : Rel Q} {w : List A} {b : ℝ}

/-- The least positive entry of this particular word suffices.
No lower bound uniform in the word is required. -/
private theorem wordFloor (s : System p qs d) (ex : Exact p w e)
    {r q : Q} (edge : e r q) : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ Thick p e w b := by
  obtain ⟨ps,all⟩ := Sem.pairs qs s.full
  obtain ⟨z,hz,h⟩ := peak ps (fun z => e z.1 z.2)
    (fun z => -p w z.1 z.2) (r,q) edge
  refine ⟨p w z.1 z.2,(ex _ _).mp hz,cap s w z.1 z.2,?_⟩
  intro i j ij
  have aux : -p w i j ≤ -p w z.1 z.2 := h (i,j) (all _) ij
  grind

private theorem longExact (s : System p qs d) (ex : Exact p w e)
    (ie : Idempotent e) (n : Nat) : Exact p (blocks w (n+1)) e := by
  induction n with
  | zero => simpa [blocks] using ex
  | succ n ih => exact exactTwice s.toLaw ie ex ih

private theorem longClosed (s : System p qs d) (ex : Exact p w e)
    (ie : Idempotent e) (hb : 0 < b) (small : b ≤ 1) (th : Thick p e w b)
    {r : Q} (recR : Recurrent e r) (n : Nat) :
    ∀ i j, e r i → e r j →
      p (blocks w (n+1)) i r - p (blocks w (n+1)) j r ≤ rate (1-b) n := by
  induction n with
  | zero =>
    intro i j _ _
    have hi := cap s (blocks w (0+1)) i r
    have hj := s.nn (blocks w (0+1)) j r
    rw [rate]
    grind
  | succ n ih =>
    intro i j ri rj
    rw [blocks,s.prod,s.prod,rate]
    refine commonMass qs s.full (p w i) (p w j) (fun k => p (blocks w (n+1)) k r)
      (s.nn w i) (s.nn w j) (s.unitMass w i) (s.unitMass w j) (rate (1-b) n)
      ?_ b hb small r (th i r (recR i ri)) (th j r (recR j rj))
    intro u v iu jv
    exact ih u v (ie.transitive ri ((ex i u).mpr iu)) (ie.transitive rj ((ex j v).mpr jv))

private theorem longTransient (s : System p qs d) (ex : Exact p w e)
    (ie : Idempotent e) (hb : 0 < b) (small : b ≤ 1) (th : Thick p e w b)
    {r : Q} (nr : ¬ Recurrent e r) (n : Nat) :
    ∀ i, p (blocks w (n+1)) i r ≤ rate (1-b) n := by
  obtain ⟨k,rk,kr⟩ : ∃ k, e r k ∧ ¬ e k r := by
    apply Classical.byContradiction
    intro bad
    exact nr (fun j rj => Classical.byContradiction (fun h => bad ⟨j,rj,h⟩))
  have off : ∀ m i, ¬ e i r → p (blocks w (m+1)) i r = 0 := by
    intro m i miss
    have lo := s.nn (blocks w (m+1)) i r
    have hi : ¬ 0 < p (blocks w (m+1)) i r :=
      fun h => miss ((longExact s ex ie m i r).mpr h)
    grind
  induction n with
  | zero =>
    intro i
    rw [rate]
    exact cap s _ i r
  | succ n ih =>
    intro i
    by_cases ir : e i r
    · have h := biasedCeiling (p := p w i) (f := fun j => p (blocks w (n+1)) j r)
        qs (s.nn w i) (rate (1-b) n) (fun j _ => ih j) k (s.full k) b hb
        (th i k (ie.transitive ir rk))
      simp only [s.unitMass,off n k kr,mul_zero,zero_add] at h
      rw [blocks,s.prod,rate]
      exact h
    · rw [off (n+1) i ir]
      exact rate_nn (by grind) _

private theorem rateLater {a : ℝ} (nn : 0 ≤ a) (small : a ≤ 1)
    (i j : Nat) (le : i ≤ j) : rate a j ≤ rate a i := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]

  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]

    have step := mul_le_mul_of_nonneg_right small (rate_nn nn j)
    rw [one_mul] at step
    rw [rate]
    exact le_trans step (ih (by omega))

/-- Along a support edge r → q the excess of the r-row over the q-row in
column r vanishes from above. For transient r this follows from escape,
and for recurrent r from a shared positive column in its closed class. -/
theorem longPower (s : System p qs d) (w : List A) {e : Rel Q} (ex : Exact p w e)
    (ie : Idempotent e) {r q : Q} (edge : e r q) (t : ℝ) (ht : 0 < t) :
    ∃ K : Nat, ∀ n : Nat, K ≤ n →
      p (blocks w n) r r - p (blocks w n) q r < t := by
  obtain ⟨δ,pos,small,th⟩ := wordFloor s ex edge
  have nn : 0 ≤ 1-δ := by grind
  obtain ⟨k,_,hk⟩ := geometric nn (by grind) t ht
  refine ⟨k+1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have later := rateLater nn (by grind) k n (by omega)
    have low : rate (1-δ) n < t := by grind
    by_cases recR : Recurrent e r
    · have rr := ie.transitive edge (recR q edge)
      exact Std.lt_of_le_of_lt (longClosed s ex ie pos small th recR n r q rr edge) low
    · have up := longTransient s ex ie pos small th recR n r
      have nonneg := s.nn (blocks w (n+1)) q r
      grind

end LT.Inv

/-! ## Periodic returns to a machine state -/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

/-- Pigeonhole with an explicit bound. The list may have repetitions. -/
private theorem collisionBy {I : Type} (xs : List I) (f : Nat → I)
    (cover : ∀ i, i ≤ xs.length → f i ∈ xs) :
    ∃ i j : Nat, i < j ∧ j ≤ xs.length ∧ f i = f j := by
  induction xs generalizing f with
  | nil =>
    have hm := cover 0 (by simp)
    simp at hm
  | cons x xs ih =>
    simp only [List.length_cons] at cover ⊢
    by_cases hit : ∃ k, k ≤ xs.length + 1 ∧ f k = x
    · obtain ⟨k,hk,fk⟩ := hit
      let shift := fun n : Nat => if n < k then n else n+1
      have top (n : Nat) (hn : n ≤ xs.length) : shift n ≤ xs.length+1 := by
        unfold shift
        split <;> omega
      by_cases again : ∃ n, n ≤ xs.length ∧ f (shift n) = x
      · obtain ⟨n,hn,fn⟩ := again
        have neq : shift n ≠ k := by unfold shift; split <;> omega
        by_cases lt : shift n < k
        · exact ⟨shift n,k,lt,hk,fn.trans fk.symm⟩
        · exact ⟨k,shift n,by omega,top n hn,fk.trans fn.symm⟩
      · have sub : ∀ n, n ≤ xs.length → f (shift n) ∈ xs := by
          intro n hn
          rcases List.mem_cons.mp (cover _ (top n hn)) with eq|mem
          · exact False.elim (again ⟨n,hn,eq⟩)
          · exact mem
        obtain ⟨i,j,lt,le,eq⟩ := ih (fun n => f (shift n)) sub
        have inc : shift i < shift j := by unfold shift; split <;> split <;> omega
        exact ⟨shift i,shift j,inc,top j le,eq⟩
    · have sub : ∀ n, n ≤ xs.length → f n ∈ xs := by
        intro n hn
        rcases List.mem_cons.mp (cover n (by omega)) with eq|mem
        · exact False.elim (hit ⟨n,by omega,eq⟩)
        · exact mem
      obtain ⟨i,j,lt,le,eq⟩ := ih f sub
      exact ⟨i,j,lt,by omega,eq⟩

/-- One bounded positive power has the same machine state as arbitrarily
late powers of the *same* word. The machine is chosen before the word. -/
theorem returnPowers (M : Machine A) (w : List A) :
    ∃ i : Nat, 0 < i ∧ i ≤ M.states.length+1 ∧
      ∀ K : Nat, ∃ j : Nat, K ≤ j ∧ M.run (blocks w i) = M.run (blocks w j) := by
  let f := fun n : Nat => M.run (blocks w (n+1))
  obtain ⟨i,j,lt,le,eq⟩ := collisionBy M.states f (fun _ _ => M.full _)
  have next (m : Nat) : f (m+1) = w.foldl M.step (f m) := by
    unfold f Machine.run
    rw [blockSnoc w (m+1),List.foldl_append]
  have more (t : Nat) : f (i+t) = f (j+t) := by
    induction t with
    | zero => exact eq
    | succ t ih => rw [Nat.add_succ,Nat.add_succ,next,next,ih]
  have late (K : Nat) : ∃ n, i ≤ n ∧ K ≤ n ∧ f i = f n := by
    induction K with
    | zero => exact ⟨i,by omega,by omega,rfl⟩
    | succ K ih =>
      obtain ⟨n,lo,hi,same⟩ := ih
      have again := more (n-i)
      rw [show i+(n-i) = n by omega] at again
      exact ⟨j+(n-i),by omega,by omega,same.trans again⟩
  refine ⟨i+1,by omega,by omega,?_⟩
  intro K
  obtain ⟨n,_,hi,h⟩ := late K
  exact ⟨n+1,by omega,h⟩

/-- One leak forces an obstruction on just two rows of a single column.
The gap is fixed before the finite-state machine is chosen. -/
def Obstruction (p : Table A Q) (r q : Q) (b : ℝ) : Prop :=
  ∀ M : Machine A, ∃ u v : List A, M.run u = M.run v ∧
    b ≤ p u r r ∧ p u q r ≤ b/4 ∧ p v r r - p v q r < b/4

theorem obstruction (s : System p qs d) (unsafeAlg : ¬ Leaktight p) :
    ∃ r q : Q, ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ Obstruction p r q b := by
  apply Classical.byContradiction
  intro none
  apply unsafeAlg
  intro l e gen il ie r q hr hq edge
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,pos,short⟩ := shortPower s gen il hr hq bad
  obtain ⟨z,_,first⟩ := short 1
  have capB := le_trans (first 1 (by norm_num) (by norm_num)).1 (Sem.cap s _ _ _)
  apply none
  refine ⟨r,q,b,pos,capB,?_⟩
  intro M
  obtain ⟨w,ex,early⟩ := short (M.states.length+1)
  obtain ⟨K,late⟩ := longPower s w ex ie edge (b/4) (by grind)
  obtain ⟨i,lo,hi,repeatState⟩ := returnPowers M w
  obtain ⟨j,hj,same⟩ := repeatState K
  exact ⟨blocks w i,blocks w j,same,(early i lo hi).1,(early i lo hi).2,late j hj⟩

end LT.Inv

/-! ## Universal scalar and matrix equivalences -/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

/-- Each scalar language may have its own automaton. Only thresholds
entirely within [0,1] are requested. Both indices are universally bound. -/
def SingletonRegular (p : Table A Q) : Prop :=
  ∀ i j (x y : ℝ), 0 ≤ x → 0 < y → x + y ≤ 1 →
    Separates (fun w => p w i j) x y

theorem matrixToSingleton (approx : MatrixApprox p) : SingletonRegular p := by
  intro i j x y _ positive _
  obtain ⟨M,out,cl⟩ := approx (y/4) (by grind)
  let L : Lang A := fun w => x + y/2 < out (M.run w) i j
  refine ⟨L,⟨M,?_⟩,?_,?_⟩
  · intro u v eq
    unfold L
    rw [eq]
  · intro w h
    have c := cl w i j
    unfold L
    grind
  · intro w h
    have c := cl w i j
    unfold L at h
    grind

/-- For a leaking system, at least one of two fixed scalar separators
fails. They have the same target state but can have different starts. -/
theorem twoCuts (s : System p qs d) (bad : ¬ SemanticLeaktight p) :
    ∃ r q : Q, ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      (¬ Separates (fun w => p w r r) (3*b/4) (b/4) ∨
       ¬ Separates (fun w => p w q r) (b/4) (b/4)) := by
  obtain ⟨r,q,b,pos,capB,obs⟩ := obstruction s (fun alg => bad (toSemantic s alg))
  refine ⟨r,q,b,pos,capB,?_⟩
  by_cases sep : Separates (fun w => p w r r) (3*b/4) (b/4)
  · right
    obtain ⟨L,⟨M,hM⟩,yes,inside⟩ := sep
    rintro ⟨G,⟨N,hN⟩,inG,low⟩
    obtain ⟨u,v,same,rr,qr,late⟩ := obs (ProductMachine.pair M N)
    rw [ProductMachine.pairRun,ProductMachine.pairRun] at same
    have hL : L v := (hM u v (congrArg Prod.fst same)).mp (yes u (by grind))
    have high := inside v hL
    have hG : G u := (hN u v (congrArg Prod.snd same)).mpr (inG v (by grind))
    have high' := low u hG
    grind
  · exact .inl sep

theorem singletonToSemantic (s : System p qs d) (reg : SingletonRegular p) :
    SemanticLeaktight p := by
  apply Classical.byContradiction
  intro leak
  obtain ⟨r,q,b,pos,small,fail⟩ := twoCuts s leak
  rcases fail with f|f
  · exact f (reg r r _ _ (by grind) (by grind) (by grind))
  · exact f (reg q r _ _ (by grind) (by grind) (by grind))

theorem semanticToMatrix (s : System p qs d) (safe : SemanticLeaktight p) :
    MatrixApprox p := by
  intro t ht
  obtain ⟨M,rep,_,near⟩ := semantic_matrix s safe t ht
  exact ⟨M,fun st => p (rep st),near⟩

theorem matrixIff (s : System p qs d) :
    MatrixApprox p ↔ SemanticLeaktight p :=
  ⟨fun ap => singletonToSemantic s (matrixToSingleton ap), semanticToMatrix s⟩

theorem singletonIff (s : System p qs d) :
    SingletonRegular p ↔ SemanticLeaktight p :=
  ⟨singletonToSemantic s, fun safe => matrixToSingleton (semanticToMatrix s safe)⟩

theorem algebraicIff (s : System p qs d) :
    MatrixApprox p ↔ Leaktight p :=
  (matrixIff s).trans (characterization s)

/-- A fixed positive error defeats every finite output machine.
This conclusion allows arbitrary real outputs, even nonstochastic ones. -/
theorem errorFloor (s : System p qs d) (bad : ¬ SemanticLeaktight p) :
    ∃ r q : Q, ∃ t : ℝ, 0 < t ∧
      ∀ (M : Machine A) (out : M.Q → Q → Q → ℝ),
      ∃ w : List A, ∃ i : Q, (i = r ∨ i = q) ∧
        (out (M.run w) i r + t < p w i r ∨ p w i r + t < out (M.run w) i r) := by
  obtain ⟨r,q,b,pos,_,obs⟩ := obstruction s (fun alg => bad (toSemantic s alg))
  refine ⟨r,q,b/8,by grind,?_⟩
  intro M out
  obtain ⟨u,v,same,rr,qr,late⟩ := obs M
  apply Classical.byContradiction
  intro none
  have bound (w : List A) (i : Q) (which : i = r ∨ i = q) :
      ¬ (out (M.run w) i r + b/8 < p w i r ∨ p w i r + b/8 < out (M.run w) i r) :=
    fun h => none ⟨w,i,which,h⟩
  have ur := bound u r (.inl rfl)
  have uq := bound u q (.inr rfl)
  have vr := bound v r (.inl rfl)
  have vq := bound v q (.inr rfl)
  rw [same] at ur uq
  grind

end LT.Inv

/-! ## Acceptance sets and the empty-set control -/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

/-- Joint quantification over start states AND accepting sets. -/
def AllRegular (p : Table A Q) (qs : List Q) : Prop :=
  ∀ i (F : Q → Prop) (x y : ℝ), 0 ≤ x → 0 < y → x + y ≤ 1 →
    Separates (fun w => mean (p w i) (indicator F).val qs) x y

theorem allIff (s : System p qs d) :
    AllRegular p qs ↔ SemanticLeaktight p := by
  constructor
  · intro all
    apply singletonToSemantic s
    intro i j x y lo pos hi
    have reg := all i (fun k => k = j) x y lo pos hi
    have eq : (fun w => mean (p w i) (indicator (fun k => k = j)).val qs) =
        (fun w => p w i j) := by
      funext w
      exact (Certificate.singletonMean qs s.nodup (p w i)
        (indicator (fun k => k = j)).val j (by simp [indicator])
          (by intro k ne; simp [indicator,ne])).1 (s.full j)
    rw [eq] at reg
    exact reg
  · exact fun safe i F x y _ pos _ => semantic_regular s safe i F x y pos

/-- The empty acceptance set is a control. It satisfies every nonnegative
threshold instance even on a leaking transition system. -/
theorem emptyAccept (p : Table A Q) (qs : List Q) (i : Q) (x y : ℝ)
    (lo : 0 ≤ x) (pos : 0 < y) :
    Separates (fun w => mean (p w i) (indicator (fun _ => False)).val qs) x y := by
  have val0 (w : List A) (xs : List Q) :
      mean (p w i) (indicator (fun _ => False)).val xs = 0 := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      rw [mean,ih]
      simp [indicator]
  refine ⟨fun _ => False,recognize_empty,?_,fun _ h => False.elim h⟩
  intro w hw
  change x + y ≤ mean (p w i) (indicator (fun _ => False)).val qs at hw
  rw [val0] at hw
  grind

end LT.Inv

/-! ## Uniform convergence along factorial powers -/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

/-- The multiplier at stage n is n!, starting with 0! = 1. -/
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

private theorem facBounds (n : Nat) : 1 ≤ fac n ∧ n ≤ fac n := by
  induction n with
  | zero => rw [fac]; omega
  | succ n ih =>
    rw [fac]
    have h := Nat.mul_le_mul_left (n+1) ih.1
    rw [Nat.mul_one] at h
    omega

private theorem multiple (k n : Nat) (pos : 0 < k) (le : k ≤ n) :
    ∃ a : Nat, fac n = a*k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    by_cases eq : k = n+1
    · exact ⟨fac n,by rw [eq,Nat.mul_comm]⟩
    obtain ⟨a,ha⟩ := ih (by omega)
    exact ⟨(n+1)*a,by rw [ha,Nat.mul_assoc]⟩

/-- Every finite-state machine stabilizes along factorial powers, with
a cutoff independent of the word. -/
theorem facSame (M : Machine A) (w : List A) (n m : Nat)
    (hn : M.states.length ≤ n) (hm : M.states.length ≤ m) :
    M.run (blocks w (fac n)) = M.run (blocks w (fac m)) := by
  let f := fun t : Nat => M.run (blocks w t)
  obtain ⟨i,j,lt,le,eq⟩ := collisionBy M.states f (fun _ _ => M.full _)
  let k := j-i
  have pos : 0 < k := by unfold k; omega
  have step (u : Nat) : f (u+1) = w.foldl M.step (f u) := by
    unfold f Machine.run
    rw [blockSnoc,List.foldl_append]
  have go (u : Nat) : f (i+u) = f (j+u) := by
    induction u with
    | zero => exact eq
    | succ u ih => rw [Nat.add_succ,Nat.add_succ,step,step,ih]
  have period (t : Nat) (hi : i ≤ t) (a : Nat) : f t = f (t + a*k) := by
    induction a with
    | zero => rw [Nat.zero_mul,Nat.add_zero]
    | succ a ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      refine ih.trans ?_
      have h := go ((t + a*k) - i)
      rw [show i+(t+a*k-i) = t+a*k by omega,
        show j+(t+a*k-i) = t+a*k+k by unfold k; omega] at h
      exact h
  obtain ⟨a,ha⟩ := multiple k n pos (by unfold k; omega)
  obtain ⟨b,hb⟩ := multiple k m pos (by unfold k; omega)
  have bn := (facBounds n).2
  have bm := (facBounds m).2
  have pn := period (fac n) (by omega) b
  have pm := period (fac m) (by omega) a
  rw [← hb] at pn
  rw [← ha,Nat.add_comm (fac m)] at pm
  exact pn.trans pm.symm

/-- Uniform Cauchy property. Both orders of n and m are quantified.
Thus this bounds absolute errors, with one cutoff for every word. -/
def FactorialCauchy (p : Table A Q) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m →
    ∀ w i j, p (blocks w (fac n)) i j - p (blocks w (fac m)) i j < t

theorem matrixToFactorial (ap : MatrixApprox p) : FactorialCauchy p := by
  intro t pos
  obtain ⟨M,out,close⟩ := ap (t/2) (by grind)
  refine ⟨M.states.length,?_⟩
  intro n m hn hm w i j
  have lo := (close (blocks w (fac n)) i j).1
  have hi := (close (blocks w (fac m)) i j).2
  rw [facSame M w n m hn hm] at lo
  grind

theorem factorialToAlgebraic (s : System p qs d) (c : FactorialCauchy p) :
    Leaktight p := by
  intro l e gen il ie r q hr hq edge
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,pos,short⟩ := shortPower s gen il hr hq bad
  have pt : 0 < b/4 := by grind
  obtain ⟨N,late⟩ := c (b/4) pt
  obtain ⟨w,ex,early⟩ := short (fac N)
  obtain ⟨x,y⟩ := early (fac N) (facBounds N).1 (Nat.le_refl _)
  obtain ⟨K,collapse⟩ := longPower s w ex ie edge (b/4) pt
  have hi := (facBounds (N+K)).2
  have fall := collapse (fac (N+K)) (by omega)
  have u := late N (N+K) (by omega) (by omega) w r r
  have v := late (N+K) N (by omega) (by omega) w q r
  grind

theorem factorialIff (s : System p qs d) :
    FactorialCauchy p ↔ SemanticLeaktight p :=
  ⟨fun c => toSemantic s (factorialToAlgebraic s c),
   fun lt => matrixToFactorial (semanticToMatrix s lt)⟩

end LT.Inv

/-! Rational tests and the usual real topology. -/
namespace LT.Sem
open Graph Lower Filter Topology

theorem entryCauchy_iff_tendsto {x : ℕ → ℝ} :
    EntryCauchy x ↔ ∃ a : ℝ, Tendsto (fun n => (x n : ℝ)) atTop (𝓝 a) := by
  constructor
  · intro h
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨t, ht, hlt⟩ := exists_between hε
    obtain ⟨N, hN⟩ := h t (id ht)
    have bound (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) : (x n : ℝ) - x m < ε := by
      exact lt_trans (id (hN n m hn hm)) hlt
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Real.dist_eq, abs_lt, neg_lt, neg_sub]
    exact ⟨bound m n hm hn, bound n m hn hm⟩
  · rintro ⟨a, ha⟩ t ht
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (t : ℝ) (id ht)
    refine ⟨N, fun n m hn hm => ?_⟩
    have he := hN n hn m hm
    rw [Real.dist_eq, abs_lt] at he
    exact id he.2

theorem tendsZero_iff_tendsto {x : ℕ → ℝ} (nn : ∀ n, 0 ≤ x n) :
    TendsZero x ↔ Tendsto (fun n => (x n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨t, ht, hlt⟩ := exists_between hε
    obtain ⟨N, hN⟩ := h t (id ht)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (id (nn n))]
    exact lt_trans (id (hN n hn)) hlt
  · intro h t ht
    obtain ⟨N, hN⟩ := h (t : ℝ) (id ht)
    refine ⟨N, fun n hn => ?_⟩
    have he := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at he
    exact id he.2

theorem posLimit_iff_pos {x : ℕ → ℝ} {a : ℝ}
    (conv : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 a)) : PosLimit x ↔ 0 < a := by
  constructor
  · rintro ⟨b, hb, N, hN⟩
    have hev : ∀ᶠ n in atTop, (b : ℝ) ≤ (x n : ℝ) :=
      eventually_atTop.mpr ⟨N, fun n hn => id (hN n hn)⟩
    exact lt_of_lt_of_le (id hb) (ge_of_tendsto conv hev)
  · intro ha
    obtain ⟨b, hb, hlt⟩ := exists_between ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp (conv.eventually_const_le hlt)
    exact ⟨b, id hb, N, fun n hn => id (hN n hn)⟩

variable {A Q : Type} {p : Table A Q} {w : ℕ → List A}

/-- Real convergence of the full transition table with the product topology. -/
def RealConverges (p : Table A Q) (w : ℕ → List A) (M : Q → Q → ℝ) : Prop :=
  Tendsto (fun n i j => (p (w n) i j : ℝ)) atTop (𝓝 M)

theorem realConverges_iff {M : Q → Q → ℝ} :
    RealConverges p w M ↔ ∀ i j, Tendsto (fun n => (coord p w i j n : ℝ)) atTop (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem converges_iff_real : Converges p w ↔ ∃ M, RealConverges p w M := by
  constructor
  · intro h
    have hx := fun i j => entryCauchy_iff_tendsto.mp (h i j)
    exact ⟨fun i j => (hx i j).choose,
      realConverges_iff.mpr fun i j => (hx i j).choose_spec⟩
  · rintro ⟨M, hM⟩ i j
    exact entryCauchy_iff_tendsto.mpr ⟨M i j, realConverges_iff.mp hM i j⟩

theorem limitSupport_eq_real {M : Q → Q → ℝ} (conv : RealConverges p w M) :
    limitSupport p w = (fun i j => 0 < M i j) :=
  funext fun i => funext fun j => propext (posLimit_iff_pos (realConverges_iff.mp conv i j))

/-- Every word has idempotent support, the real matrix limit has idempotent
support, and a positive edge between recurrent states vanishes in that limit. -/
def RealLeak (p : Table A Q) (w : ℕ → List A) : Prop :=
  (∀ n, Idempotent (supp p (w n))) ∧
  ∃ M : Q → Q → ℝ, RealConverges p w M ∧ Idempotent (fun i j => 0 < M i j) ∧
    ∃ i j, Recurrent (fun a b => 0 < M a b) i ∧ Recurrent (fun a b => 0 < M a b) j ∧
      M i j = 0 ∧ ∀ n, 0 < p (w n) i j

def RealLeaktight (p : Table A Q) : Prop := ∀ w, ¬ RealLeak p w

/-- Positivity of the leaking edge provides the nonnegativity needed for the
one-sided zero test. No extra assumption on other entries is needed. -/
theorem leak_iff_real : Leak p w ↔ RealLeak p w := by
  constructor
  · rintro ⟨hi, h, hm, i, j, ri, rj, hz, hp⟩
    obtain ⟨M, conv⟩ := converges_iff_real.mp h
    rw [limitSupport_eq_real conv] at hm ri rj
    have hz' : Tendsto (fun n => (coord p w i j n : ℝ)) atTop (𝓝 0) :=
      (tendsZero_iff_tendsto (x := coord p w i j) (fun n => (hp n).le)).mp hz
    exact ⟨hi, M, conv, hm, i, j, ri, rj, tendsto_nhds_unique (realConverges_iff.mp conv i j) hz', hp⟩
  · rintro ⟨hi, M, conv, hm, i, j, ri, rj, hz, hp⟩
    rw [← limitSupport_eq_real conv] at hm ri rj
    have hc := realConverges_iff.mp conv i j
    rw [hz] at hc
    exact ⟨hi, converges_iff_real.mpr ⟨M, conv⟩, hm, i, j, ri, rj,
      (tendsZero_iff_tendsto (x := coord p w i j) (fun n => (hp n).le)).mpr hc, hp⟩

theorem semantic_iff_real : SemanticLeaktight p ↔ RealLeaktight p :=
  forall_congr' fun _ => not_congr leak_iff_real
end LT.Sem


namespace LT.Spec

variable {A Q : Type} [Fintype Q]

/-- A uniform gap for all eigenvalues strictly inside the unit disk.
No restriction on the number or period of peripheral eigenvalues. -/
def UniformGap (p : List A → Q → Q → ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ (w : List A) (z : ℂ) (v : Q → ℂ),
    v ≠ 0 → (∀ i, ∑ j, (p w i j : ℂ) * v j = z * v i) →
    ‖z‖ < 1 → ‖z‖ ≤ 1 - γ

/-- Right eigenvectors of one block are eigenvectors of every positive power. -/
theorem eigPowers (p : List A → Q → Q → ℝ) (pow : List A → Nat → Q → Q → ℝ)
    (one : ∀ w, pow w 1 = p w)
    (step : ∀ w k, 0 < k → ∀ i j, pow w (k+1) i j = ∑ l, p w i l * pow w k l j)
    (w : List A) (z : ℂ) (v : Q → ℂ)
    (hv : ∀ i, ∑ j, (p w i j : ℂ) * v j = z * v i)
    (k : Nat) (hk : 0 < k) (i : Q) :
    ∑ j, (pow w k i j : ℂ) * v j = z^k * v i := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction generalizing i with
  | base => rw [one, pow_one, hv]
  | succ k hk ih =>
    have cast (j : Q) : (pow w (k+1) i j : ℂ) =
        ∑ l, (p w i l : ℂ) * (pow w k l j : ℂ) := by
      rw [step w k hk]
      change (Complex.ofRealHom) (∑ l, p w i l * pow w k l j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun _ _ => Complex.ofReal_mul _ _)
    calc
      _ = ∑ j, ∑ l, (p w i l : ℂ) * ((pow w k l j : ℂ) * v j) := by
        simp only [cast, Finset.sum_mul, mul_assoc]
      _ = ∑ l, (p w i l : ℂ) * (z^k * v l) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ih]
      _ = z^k * (∑ l, (p w i l : ℂ) * v l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = z^(k+1) * v i := by rw [hv, pow_succ, mul_assoc]

private theorem maxComponent [Nonempty Q] (v : Q → ℂ) (hv : v ≠ 0) :
    ∃ r, 0 < ‖v r‖ ∧ ∀ j, ‖v j‖ ≤ ‖v r‖ := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    Finset.univ_nonempty
  have bound (j : Q) := hr j (Finset.mem_univ _)
  refine ⟨r, ?_, bound⟩
  by_contra! hn
  apply hv
  funext j
  exact norm_eq_zero.mp (le_antisymm ((bound j).trans hn) (norm_nonneg _))

/-- Control the difference on a common eigenvector from entrywise estimates. -/
private theorem eigenDifference [Nonempty Q] (a b : Q → Q → ℝ) (x y : ℂ)
    (v : Q → ℂ) (hv : v ≠ 0)
    (ha : ∀ r, ∑ s, (a r s : ℂ) * v s = x * v r)
    (hb : ∀ r, ∑ s, (b r s : ℂ) * v s = y * v r)
    (t : ℝ) (ht : 0 < t)
    (small : ∀ r s, |(a r s : ℝ) - (b r s : ℝ)| < t) :
    ‖x - y‖ ≤ Fintype.card Q * t := by
  obtain ⟨r, pos, bound⟩ := maxComponent v hv
  have rat (s : Q) : ‖(a r s : ℂ) - (b r s : ℂ)‖ ≤ t := by
    rw [
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (small r s).le
  apply le_of_mul_le_mul_right _ pos
  rw [← Complex.norm_mul, sub_mul, ← ha, ← hb, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have part (s : Q) :
      ‖(a r s : ℂ) * v s - (b r s : ℂ) * v s‖ ≤ t * ‖v r‖ := by
    rw [← sub_mul, Complex.norm_mul]
    exact mul_le_mul (rat s) (bound s) (norm_nonneg _) ht.le
  exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => part j)).trans
    (by rw [Finset.card_univ, nsmul_eq_mul, mul_assoc])

theorem gapAt [Nonempty Q] (p : List A → Q → Q → ℝ)
    (pow : List A → Nat → Q → Q → ℝ)
    (eig : ∀ (w : List A) (z : ℂ) (v : Q → ℂ),
      (∀ i, ∑ j, (p w i j : ℂ) * v j = z * v i) →
      ∀ (k : Nat), 0 < k → ∀ i, ∑ j, (pow w k i j : ℂ) * v j = z^k * v i)
    (close : ∃ K : Nat, ∀ w, ∃ i : Nat, 0 < i ∧ i ≤ K ∧
      ∀ N : Nat, ∃ j : Nat, N ≤ j ∧ ∀ r s, |(pow w i r s : ℝ) - (pow w j r s : ℝ)| < (1/4) / Fintype.card Q) :
    UniformGap p := by
  have hd : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have ht : (0 : ℝ) < (1/4) / Fintype.card Q := div_pos (by norm_num) hd
  obtain ⟨K, uniform⟩ := close
  obtain ⟨i₀, pos₀, le₀, _⟩ := uniform []
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (pos₀.trans_le le₀)
  refine ⟨(1/2)/K, div_pos (by norm_num) hK, ?_⟩
  intro w z v hv he hz
  obtain ⟨i, hi, hiK, repeatAt⟩ := uniform w
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1/4 by norm_num) hz
  obtain ⟨j,hj,small⟩ := repeatAt (N+1)
  have pj : 0 < j := (Nat.succ_pos N).trans_le hj
  have diff := eigenDifference _ _ _ _ v hv (eig w z v he i hi) (eig w z v he j pj) _ ht small
  rw [mul_div_cancel₀ _ hd.ne'] at diff
  have late := (pow_le_pow_of_le_one (norm_nonneg z) hz.le
    ((Nat.le_succ N).trans hj)).trans_lt hN
  have early : ‖z‖ ^ i ≤ 1/2 := by
    have hh := (norm_sub_norm_le (z^i) (z^j)).trans diff
    rw [Complex.norm_pow, Complex.norm_pow] at hh
    linarith only [hh,late]
  have u := (pow_le_pow_of_le_one (norm_nonneg z) hz.le hiK).trans early
  have ber := one_add_mul_le_pow (show -2 ≤ ‖z‖ - 1 by linarith [norm_nonneg z]) K
  rw [add_sub_cancel] at ber
  apply le_sub_comm.mpr
  apply (div_le_iff₀ hK).mpr
  linarith only [ber,u]

theorem gap [Nonempty Q] (p : List A → Q → Q → ℝ)
    (pow : List A → Nat → Q → Q → ℝ)
    (eig : ∀ (w : List A) (z : ℂ) (v : Q → ℂ),
      (∀ i, ∑ j, (p w i j : ℂ) * v j = z * v i) →
      ∀ (k : Nat), 0 < k → ∀ i, ∑ j, (pow w k i j : ℂ) * v j = z^k * v i)
    (close : ∀ t : ℝ, 0 < t → ∃ K : Nat, ∀ w, ∃ i : Nat, 0 < i ∧ i ≤ K ∧
      ∀ N : Nat, ∃ j : Nat, N ≤ j ∧ ∀ r s, |(pow w i r s : ℝ) - (pow w j r s : ℝ)| < t) :
    UniformGap p := by
  have hd : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  exact gapAt p pow eig (close _ (div_pos (by norm_num) hd))

end LT.Spec

/-! ### Spectral and topological consequences for finite-state systems -/
namespace LT.Closure
open Filter Topology LT.Inv LT.Sem LT.Lower
noncomputable section

variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

private theorem explicitMean [DecidableEq Q] (xs : List Q) (h : xs.Nodup)
    (a b : Q → ℝ) : mean a b xs = ∑ i ∈ xs.toFinset, a i * b i := by
  induction xs with
  | nil => simp [mean]
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    rw [mean, ih nd, List.toFinset_cons, Finset.sum_insert (by simpa using fresh)]

def entries (p : Table A Q) (w : List A) : Q → Q → ℝ :=
  fun i j => p w i j

def carrier (p : Table A Q) : Set (Q → Q → ℝ) := closure (Set.range (entries p))

def wp (p : Table A Q) (w : List A) (n : Nat) := p (blocks w n)

theorem one (w : List A) : wp p w 1 = p w := by simp [wp, blocks]

variable [Fintype Q]

theorem step (s : System p qs d) (w : List A) (n : Nat) (_ : 0 < n) (i j : Q) :
    wp p w (n+1) i j = ∑ l, p w i l * wp p w n l j := by
  classical
  have full : qs.toFinset = Finset.univ := by ext x; simp [s.full x]
  unfold wp
  rw [blocks, s.prod, explicitMean _ s.nodup, full]

theorem gapForward (s : System p qs d) (safe : SemanticLeaktight p) :
    Spec.UniformGap p := by
  let : Nonempty Q := ⟨s.start⟩
  apply Spec.gap p (wp p) (Spec.eigPowers p (wp p) one (step s))
  intro t ht
  obtain ⟨a,ha,atiny⟩ := exists_between (half_pos ht)
  have ha' : 0 < a := by exact_mod_cast ha
  obtain ⟨M,out,h⟩ := (matrixIff s).mpr safe a ha'
  refine ⟨M.states.length+1, ?_⟩
  intro w
  obtain ⟨i,hi,hiM,repeatAt⟩ := returnPowers M w
  refine ⟨i, hi, hiM, ?_⟩
  intro N
  obtain ⟨j,hj,he⟩ := repeatAt N
  refine ⟨j,hj,?_⟩
  intro r u
  have x := h (blocks w i) r u
  have y := h (blocks w j) r u
  rw [he] at x
  have v : |wp p w i r u - wp p w j r u| < a+a := by
    apply abs_lt.mpr
    unfold wp
    constructor <;> linarith only [x.1,x.2,y.1,y.2]
  have v' : |(wp p w i r u : ℝ) - (wp p w j r u : ℝ)| < (a:ℝ)+a := by exact_mod_cast v
  exact v'.trans (by linarith only [atiny])

variable [DecidableEq Q]

def fpow (k : Nat) (X : Q → Q → ℝ) (i j : Q) : ℝ :=
  ((Matrix.of X) ^ k.factorial) i j

/-- The topological statement includes existence of the factorial limit on the entire closure. -/
def ContinuousOmega (p : Table A Q) : Prop :=
  ∃ Ω : (Q → Q → ℝ) → Q → Q → ℝ, ContinuousOn Ω (carrier p) ∧
    ∀ X ∈ carrier p, Tendsto (fun k => fpow k X) atTop (𝓝 (Ω X))

theorem contPower (n : Nat) (i j : Q) :
    Continuous (fun X : Q → Q → ℝ => ((Matrix.of X)^n) i j) := by
  induction n generalizing i with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply, Matrix.of_apply]
    apply continuous_finsetSum
    intro k _
    have cm : Continuous (fun X : Q → Q → ℝ => X i k) := by fun_prop
    exact cm.mul (ih k)

theorem contF (n : Nat) (i j : Q) :
    Continuous (fun X : Q → Q → ℝ => fpow n X i j) := contPower _ i j

theorem powerEntry (s : System p qs d) (w : List A) (n : Nat) (hn : 0 < n) (i j : Q) :
    ((Matrix.of (entries p w))^n) i j = (wp p w n i j : ℝ) := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction generalizing i with
  | base => rw [pow_one, one]; rfl
  | succ n hn ih =>
    rw [pow_succ', Matrix.mul_apply, step s w n hn]
    change _ = (RingHom.id ℝ) (∑ l, p w i l * wp p w n l j)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ih, map_mul]
    rfl

theorem complexPower (s : System p qs d) (w : List A) (n : Nat) (hn : 0 < n) (i j : Q) :
    ((Matrix.of (fun r u => (p w r u : ℂ)))^n) i j = (wp p w n i j : ℂ) := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction generalizing i with
  | base => rw [pow_one, one]; rfl
  | succ n hn ih =>
    rw [pow_succ', Matrix.mul_apply, step s w n hn]
    change _ = (Complex.ofRealHom) (∑ l, p w i l * wp p w n l j)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ih, map_mul]
    rfl

theorem facEq (k : Nat) : fac k = k.factorial := by
  induction k with
  | zero => rfl
  | succ n ih => rw [fac, Nat.factorial_succ, ih]

theorem wordF (s : System p qs d) (w : List A) (k : Nat) (i j : Q) :
    fpow k (entries p w) i j = (p (blocks w (fac k)) i j : ℝ) := by
  rw [facEq]
  exact powerEntry s w _ (Nat.factorial_pos k) i j

theorem onClosure (s : System p qs d) (safe : SemanticLeaktight p) (i j : Q)
    (ε : ℝ) (he : 0 < ε) : ∃ N : Nat, ∀ m ≥ N, ∀ n ≥ N, ∀ X ∈ carrier p,
      dist (fpow m X i j) (fpow n X i j) < ε := by
  obtain ⟨a,ha,ae⟩ := exists_between he
  have ha' : 0 < a := by exact_mod_cast ha
  obtain ⟨N,hN⟩ := (factorialIff s).mpr safe a ha'
  refine ⟨N, ?_⟩
  intro m hm n hn X hX
  suffices dist (fpow m X i j) (fpow n X i j) ≤ (a : ℝ) from this.trans_lt ae
  refine closure_minimal (t := {Y | dist (fpow m Y i j) (fpow n Y i j) ≤ (a : ℝ)})
    ?_ (isClosed_le ((contF m i j).dist (contF n i j)) continuous_const) hX
  rintro _ ⟨w,rfl⟩
  change dist (fpow m (entries p w) i j) (fpow n (entries p w) i j) ≤ (a : ℝ)
  rw [wordF s, wordF s, Real.dist_eq]
  have h : |p (blocks w (fac m)) i j - p (blocks w (fac n)) i j| < a := by
    refine abs_lt.mpr ⟨?_,hN m n hm hn w i j⟩
    linarith only [hN n m hn hm w i j]
  exact_mod_cast h.le

theorem uniformLimit (s : System p qs d) (safe : SemanticLeaktight p) (i j : Q) :
    ∃ f : (Q → Q → ℝ) → ℝ,
      TendstoUniformlyOn (fun k X => fpow k X i j) f atTop (carrier p) := by
  have single (X : Q → Q → ℝ) :
      ∃ y : ℝ, X ∈ carrier p → Tendsto (fun k => fpow k X i j) atTop (𝓝 y) := by
    by_cases hX : X ∈ carrier p
    · have hc : CauchySeq (fun k => fpow k X i j) := by
        apply Metric.cauchySeq_iff.mpr
        intro ε he
        obtain ⟨N,hN⟩ := onClosure s safe i j ε he
        exact ⟨N,fun m hm n hn => hN m hm n hn X hX⟩
      obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => False.elim (hX h)⟩
  choose f hf using single
  refine ⟨f,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := onClosure s safe i j _ (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn X hX
  have u : dist (f X) (fpow n X i j) ≤ ε/2 := by
    apply le_of_tendsto ((hf X hX).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN m hm n hn X hX).le
  exact u.trans_lt (half_lt_self he)

theorem omegaForward (s : System p qs d) (safe : SemanticLeaktight p) :
    ContinuousOmega p := by
  choose f hf using uniformLimit s safe
  refine ⟨fun X i j => f i j X,continuousOn_pi.mpr (fun i => continuousOn_pi.mpr
    (fun j => (hf i j).continuousOn (Eventually.frequently
      (Eventually.of_forall (fun k => (contF k i j).continuousOn))))), ?_⟩
  intro X hX
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
    (fun j => (hf i j).tendsto_at hX))

/-- Use the same two coordinates at all powers. The short window grows along
a convergent subsequence. Each individual word still loses the row difference. -/
theorem omegaReverse (s : System p qs d) (h : ContinuousOmega p) :
    SemanticLeaktight p := by
  obtain ⟨Ω,cont,lim⟩ := h
  apply toSemantic s
  intro l e gen il ie r q hr hq edge
  by_contra bad
  obtain ⟨b,pos,short⟩ := shortPower s gen il hr hq bad
  choose w hw early using short
  let X := fun n => entries p (w n)
  have bound (n : Nat) : X n ∈ Set.Icc (fun _ _ => (0:ℝ)) (fun _ _ => (1:ℝ)) := by
    constructor
    · intro i j
      change (0:ℝ) ≤ (p (w n) i j : ℝ)
      exact_mod_cast s.nn (w n) i j
    · intro i j
      change (p (w n) i j : ℝ) ≤ 1
      exact_mod_cast cap s (w n) i j
  obtain ⟨Y,_,φ,mono,conv⟩ := isCompact_Icc.tendsto_subseq bound
  have hx (n : Nat) : X n ∈ carrier p := subset_closure ⟨w n,rfl⟩
  have hy : Y ∈ carrier p :=
    mem_closure_of_tendsto conv (Eventually.of_forall (fun n => ⟨w (φ n),rfl⟩))
  have comp : Tendsto (Ω ∘ (X ∘ φ)) atTop (𝓝 (Ω Y)) :=
    (cont Y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨conv, Eventually.of_forall (fun n => hx (φ n))⟩)
  have diff (V : Q → Q → ℝ) (hv : V ∈ carrier p) :
      Tendsto (fun k => fpow k V r r - fpow k V q r)
        atTop (𝓝 (Ω V r r - Ω V q r)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (lim V hv) r) r).sub
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (lim V hv) q) r)
  have late (n : Nat) : Ω (X n) r r - Ω (X n) q r ≤ (b:ℝ)/4 := by
    obtain ⟨K,hK⟩ := longPower s (w n) (hw n) ie edge (b/4) (by linarith)
    apply le_of_tendsto (diff (X n) (hx n))
    filter_upwards [eventually_ge_atTop K] with k hk
    dsimp only [X]
    rw [wordF s,wordF s]
    exact_mod_cast (hK _ (hk.trans (facBounds k).2)).le
  have top : Ω Y r r - Ω Y q r ≤ (b:ℝ)/4 := by
    apply le_of_tendsto ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp comp r) r).sub
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp comp q) r))
    exact Eventually.of_forall (fun n => late (φ n))
  have low : (b:ℝ) - (b:ℝ)/4 ≤ Ω Y r r - Ω Y q r := by
    apply ge_of_tendsto (diff Y hy)
    apply Eventually.of_forall
    intro k
    apply ge_of_tendsto ((((contF k r r).sub (contF k q r)).tendsto Y).comp conv)
    filter_upwards [eventually_ge_atTop (fac k)] with n hn
    change (b:ℝ) - (b:ℝ)/4 ≤ fpow k (entries p (w (φ n))) r r - fpow k (entries p (w (φ n))) q r
    rw [wordF s,wordF s]
    obtain ⟨a,c⟩ := early (φ n) (fac k) (facBounds k).1 (hn.trans (mono.id_le n))
    exact_mod_cast sub_le_sub a c
  have br : (0:ℝ) < b := by exact_mod_cast pos
  linarith only [br,low,top]

theorem omegaIff (s : System p qs d) :
    ContinuousOmega p ↔ SemanticLeaktight p :=
  ⟨omegaReverse s,omegaForward s⟩

end
end LT.Closure


/-! Vanishing of the absolute row difference along an idempotent support edge. -/
namespace LT.Inv
open Graph Lower Sem
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

theorem longBoth (s : System p qs d) (w : List A) {e : Rel Q} (ex : Exact p w e)
    (ie : Idempotent e) {r q : Q} (edge : e r q) (t : ℝ) (ht : 0 < t) :
    ∃ K : Nat, ∀ n : Nat, K ≤ n →
      (p (blocks w n) r r - p (blocks w n) q r < t ∧
       p (blocks w n) q r - p (blocks w n) r r < t) := by
  obtain ⟨δ,pos,small,th⟩ := wordFloor s ex edge
  have nn : 0 ≤ 1-δ := by grind
  obtain ⟨k,_,hk⟩ := geometric nn (by grind) t ht
  refine ⟨k+1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have later := rateLater nn (by grind) k n (by omega)
    have low : rate (1-δ) n < t := by grind
    by_cases recR : Recurrent e r
    · have rr := ie.transitive edge (recR q edge)
      have dec := longClosed s ex ie pos small th recR n
      exact ⟨Std.lt_of_le_of_lt (dec r q rr edge) low,
        Std.lt_of_le_of_lt (dec q r edge rr) low⟩
    · have upR := longTransient s ex ie pos small th recR n r
      have upQ := longTransient s ex ie pos small th recR n q
      have nnQ := s.nn (blocks w (n+1)) q r
      have nnR := s.nn (blocks w (n+1)) r r
      grind

end LT.Inv



namespace LT.Spec
open Polynomial Matrix Filter
open scoped Topology

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/- A decaying row difference has only decaying modes.  This argument does
   not require aperiodicity, diagonalizability or continuity of the roots. -/
private noncomputable def orbit (r q : Q) (M B : Matrix Q Q ℂ) (n : ℕ) : ℂ :=
  (M^n * B) r r - (M^n * B) q r

private theorem diffStep (r q : Q) (M B : Matrix Q Q ℂ) (z : ℂ) (n : ℕ) :
    orbit r q M (aeval M (X - C z) * B) n =
      orbit r q M B (n+1) - z * orbit r q M B n := by
  simp only [orbit, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    sub_mul, Matrix.smul_mul, one_mul, mul_sub, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, pow_succ, Matrix.mul_assoc]
  ring

private theorem polynomialLimit (r q : Q) (M B : Matrix Q Q ℂ)
    (tend : Tendsto (orbit r q M B) atTop (𝓝 0)) (p : ℂ[X]) :
    Tendsto (orbit r q M (aeval M p * B)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p t hp ht =>
    have e : orbit r q M (aeval M (p+t) * B) =
        fun n => orbit r q M (aeval M p * B) n + orbit r q M (aeval M t * B) n := by
      funext n
      simp only [orbit, map_add, add_mul, mul_add, Matrix.add_apply]
      ring
    rw [e]
    simpa only [add_zero] using hp.add ht
  | monomial k a =>
    have e : orbit r q M (aeval M (monomial k a) * B) =
        fun n => a * orbit r q M B (n+k) := by
      funext n
      simp only [orbit, ← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul,
        Matrix.smul_apply, smul_eq_mul, pow_add, Matrix.mul_assoc, mul_sub]
    rw [e]
    simpa only [Function.comp_def, mul_zero] using
      (tend.comp (tendsto_add_atTop_nat k)).const_mul a

private theorem killLarge (f : ℕ → ℂ) (z : ℂ) (large : 1 ≤ ‖z‖)
    (tend : Tendsto f atTop (𝓝 0)) (eq : ∀ n, f (n+1) - z * f n = 0) :
    ∀ n, f n = 0 := by
  have mono : Monotone fun k => ‖f k‖ := by
    apply monotone_nat_of_le_succ
    intro k
    change ‖f k‖ ≤ ‖f (k+1)‖
    rw [sub_eq_zero.mp (eq k), norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) large
  intro n
  by_contra ne
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp tend _ (norm_pos_iff.mpr ne)
  have h := hN (n+N) (Nat.le_add_left _ _)
  rw [dist_zero_right] at h
  exact (mono (Nat.le_add_right n N)).not_gt h

private theorem rootEigen (M : Matrix Q Q ℂ) (z : ℂ) (root : M.charpoly.IsRoot z) :
    ∃ v : Q → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, M i j * v j = z * v i := by
  rw [IsRoot.def, Matrix.eval_charpoly] at root
  obtain ⟨v, ne, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr root
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply] at eq
  refine ⟨v,ne,fun i => ?_⟩
  change (M *ᵥ v) i = _
  rw [← eq, Matrix.mulVec_diagonal]

private theorem smallStep {ρ D b : ℝ}
    (nonneg : 0 ≤ ρ) (hb : 0 < b)
    (f : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ ≤ ρ)
    (N : ℕ) (start : ‖f N‖ ≤ D)
    (small : ∀ n, N ≤ n → ‖f (n+1) - z * f n‖ < (1-ρ)*(b/2)) (k : ℕ) :
    ‖f (N+k)‖ ≤ ρ^k * D + b/2 := by
  induction k with
  | zero => rw [pow_zero, one_mul, Nat.add_zero]; linarith only [start,hb]
  | succ k ih =>
    have le := norm_le_norm_sub_add (f (N+k+1)) (z * f (N+k))
    rw [norm_mul] at le
    have mul := mul_le_mul hz ih (norm_nonneg _) nonneg
    rw [pow_succ]
    change ‖f (N+k+1)‖ ≤ _
    linarith only [le,mul,small (N+k) (Nat.le_add_right _ _)]


/-- Uniform time bound for every decaying observable annihilated by a monic
polynomial of degree d whose open-disk roots have modulus at most ρ. -/
private theorem boundedTime (r q : Q) (ρ : ℝ) (nonneg : 0 ≤ ρ) (lt : ρ < 1)
    (d : ℕ) (D b : ℝ) (hd : 0 < D) (hb : 0 < b) :
    ∃ K : ℕ, 0 < K ∧ ∀ (M B : Matrix Q Q ℂ) (p : ℂ[X]),
      p.Monic → p.natDegree = d →
      (∀ z : ℂ, p.IsRoot z → ‖z‖ < 1 → ‖z‖ ≤ ρ) →
      (∀ n : ℕ, 0 < n → ‖orbit r q M B n‖ ≤ D) →
      Tendsto (orbit r q M B) atTop (𝓝 0) →
      (∀ n, orbit r q M (aeval M p * B) n = 0) →
      ∀ n, K ≤ n → ‖orbit r q M B n‖ < b := by
  induction d generalizing D b with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro M B p mon deg _ _ _ ann n _
    have c := mon.coeff_natDegree
    rw [deg] at c
    have ep : p = 1 := by rw [eq_C_of_natDegree_eq_zero deg,c,map_one]
    rw [ep,map_one,one_mul] at ann
    rw [ann,norm_zero]
    exact hb
  | succ d ih =>
    have half : 0 < b/2 := half_pos hb
    have small : 0 < (1-ρ)*(b/2) := mul_pos (sub_pos.mpr lt) half
    obtain ⟨N,hN,lower⟩ := ih (D+D) _ (add_pos hd hd) small
    obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (div_pos half hd) lt
    refine ⟨N+J,hN.trans_le (Nat.le_add_right _ _),?_⟩
    intro M B p mon deg gap limD tend ann n hn
    have pos : 0 < p.natDegree := by rw [deg]; exact Nat.succ_pos _
    obtain ⟨z,root⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp pos).ne'
    obtain ⟨t,fac⟩ := dvd_iff_isRoot.mpr root
    have tmon : t.Monic := (monic_X_sub_C z).of_mul_monic_left (fac ▸ mon)
    have tdeg : t.natDegree = d := by
      rw [fac, natDegree_mul (X_sub_C_ne_zero z) tmon.ne_zero, natDegree_X_sub_C] at deg
      omega
    have tgap (u : ℂ) (h : t.IsRoot u) : ‖u‖ < 1 → ‖u‖ ≤ ρ := by
      apply gap
      rw [IsRoot.def, fac, eval_mul, IsRoot.def.mp h,mul_zero]
    have nN : N ≤ n := (Nat.le_add_right _ _).trans hn
    by_cases hz : ‖z‖ < 1
    · let B' := aeval M (X-C z) * B
      have limD' (k : ℕ) (hk : 0 < k) : ‖orbit r q M B' k‖ ≤ D+D := by
        dsimp only [B']
        rw [diffStep]
        apply (norm_sub_le _ _).trans
        apply add_le_add (limD _ (Nat.succ_pos _))
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans (limD k hk)
      have ann' : ∀ m, orbit r q M (aeval M t * B') m = 0 := by
        rw [fac,mul_comm (X-C z),map_mul,Matrix.mul_assoc] at ann
        exact ann
      have bound := lower M B' t tmon tdeg tgap limD'
        (polynomialLimit r q M B tend _) ann'
      have short (k : ℕ) (hk : N ≤ k) :
          ‖orbit r q M B (k+1) - z * orbit r q M B k‖ < (1-ρ)*(b/2) := by
        rw [← diffStep]
        exact bound k hk
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le nN
      have ge : J ≤ k := by omega
      have pow : ρ^k * D < b/2 :=
        (lt_div_iff₀ hd).mp ((pow_le_pow_of_le_one nonneg lt.le ge).trans_lt hJ)
      rw [ek]
      apply lt_of_le_of_lt (smallStep nonneg hb _ z (gap z root hz) N (limD N hN) short k)
      linarith only [pow]
    · have ann' : ∀ m, orbit r q M (aeval M t * B) m = 0 := by
        apply killLarge _ z (le_of_not_gt hz) (polynomialLimit r q M B tend t)
        rw [fac,map_mul,Matrix.mul_assoc] at ann
        intro m
        rw [← diffStep]
        exact ann m
      have bound := lower M B t tmon tdeg tgap
        (fun k hk => (limD k hk).trans (le_add_of_nonneg_right hd.le)) tend ann' n nN
      exact bound.trans_le ((mul_le_of_le_one_left half.le (sub_le_self _ nonneg)).trans
        (half_le_self hb.le))

theorem noWindow (γ b : ℝ) (hg : 0 < γ) (hb : 0 < b) (r q : Q) :
    ∃ K : Nat, ∀ M : Matrix Q Q ℂ,
      (∀ (z : ℂ) (v : Q → ℂ), v ≠ 0 →
        (∀ i, ∑ j, M i j * v j = z * v i) → ‖z‖ < 1 → ‖z‖ ≤ 1 - γ) →
      (∀ n : Nat, 0 < n → ‖(M^n) r r - (M^n) q r‖ ≤ 2) →
      (∀ t : ℝ, 0 < t → ∃ N : Nat, ∀ n : Nat, N ≤ n → ‖(M^n) r r - (M^n) q r‖ < t) →
      ¬ (∀ n : Nat, 0 < n → n ≤ K → b ≤ ‖(M^n) r r - (M^n) q r‖) := by
  let ρ := max 0 (1-γ)
  have hρ : ρ < 1 := max_lt zero_lt_one (sub_lt_self _ hg)
  obtain ⟨K,hK,unif⟩ := boundedTime r q ρ (le_max_left _ _) hρ (Fintype.card Q) 2 b
    (by norm_num) hb
  refine ⟨K,?_⟩
  intro M gap limD tend window
  have limD' (n : ℕ) (hn : 0 < n) : ‖orbit r q M 1 n‖ ≤ 2 := by
    simpa only [orbit,mul_one] using limD n hn
  have tend' : Tendsto (orbit r q M 1) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    simpa only [orbit,mul_one,dist_zero_right] using tend
  have ann (n : ℕ) : orbit r q M (aeval M M.charpoly * 1) n = 0 := by
    simp [orbit, Matrix.aeval_self_charpoly]
  have pgap (z : ℂ) (root : M.charpoly.IsRoot z) (hz : ‖z‖ < 1) : ‖z‖ ≤ ρ := by
    obtain ⟨v,hv,he⟩ := rootEigen M z root
    exact (gap z v hv he hz).trans (le_max_right _ _)
  have bound := unif M 1 M.charpoly M.charpoly_monic M.charpoly_natDegree_eq_dim
    pgap limD' tend' ann K le_rfl
  simp only [orbit,mul_one] at bound
  exact bound.not_ge (window K hK le_rfl)

end LT.Spec





namespace LT.Closure
open LT.Inv LT.Sem LT.Lower

variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ} [Fintype Q]

/-- The same two rows cannot remain separated throughout arbitrarily long
initial windows and then coalesce if the open-disk spectrum is uniformly bounded. -/
theorem gapReverse (s : System p qs d) (h : Spec.UniformGap p) :
    SemanticLeaktight p := by
  classical
  obtain ⟨γ,hγ,gap⟩ := h
  apply toSemantic s
  intro l e gen il ie r q hr hq edge
  by_contra bad
  obtain ⟨b,pos,short⟩ := shortPower s gen il hr hq bad
  have br : 0 < (b : ℝ) := by exact_mod_cast pos
  obtain ⟨K,hK⟩ := Spec.noWindow γ ((b : ℝ)/2) hγ (half_pos br) r q
  obtain ⟨w,ex,early⟩ := short K
  let M : Matrix Q Q ℂ := Matrix.of (fun i j => (p w i j : ℂ))
  have key (n : Nat) (hn : 0 < n) :
      ‖(M^n) r r - (M^n) q r‖ =
        |(p (blocks w n) r r : ℝ) - (p (blocks w n) q r : ℝ)| := by
    unfold M
    rw [complexPower s w n hn, complexPower s w n hn,
       ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rfl
  refine hK M (gap w) ?_ ?_ ?_
  · intro n hn
    rw [key n hn]
    have h₁ := s.nn (blocks w n) r r
    have h₂ := s.nn (blocks w n) q r
    have h₃ := cap s (blocks w n) r r
    have h₄ := cap s (blocks w n) q r
    have est : |p (blocks w n) r r - p (blocks w n) q r| ≤ 2 := by
      apply abs_le.mpr
      constructor <;> linarith only [h₁,h₂,h₃,h₄]
    exact_mod_cast est
  · intro t ht
    obtain ⟨a,ha,atiny⟩ := exists_between ht
    have ha' : 0 < a := by exact_mod_cast ha
    obtain ⟨N,late⟩ := longBoth s w ex ie edge a ha'
    refine ⟨N+1,?_⟩
    intro n hn
    rw [key n (by omega)]
    apply lt_trans _ atiny
    obtain ⟨x,y⟩ := late n (by omega)
    have est : |p (blocks w n) r r - p (blocks w n) q r| < a :=
      abs_lt.mpr ⟨by linarith only [y],x⟩
    exact_mod_cast est
  · intro n hn le
    rw [key n hn]
    obtain ⟨x,y⟩ := early n hn le
    have est : b/2 ≤ p (blocks w n) r r - p (blocks w n) q r := by
      linarith only [x,y,pos]
    apply le_trans _ (le_abs_self _)
    exact_mod_cast est

theorem gapIff (s : System p qs d) : Spec.UniformGap p ↔ SemanticLeaktight p :=
  ⟨gapReverse s, gapForward s⟩

end LT.Closure

/-! Real accuracies, real-valued output tables and arbitrary real thresholds. -/
namespace LT.Sem
open Lower LT.Inv
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

def RealSeparates (f : List A → ℝ) (x y : ℝ) : Prop :=
  ∃ L : Lang A, Recognized L ∧
    (∀ w, x + y ≤ f w → L w) ∧ (∀ w, L w → x < f w)


























theorem semantic_real_regular (s : System p qs d) (safe : RealLeaktight p)
    (i : Q) (accept : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    RealSeparates (fun w => (mean (p w i) (indicator accept).val qs : ℝ)) x y :=
  semantic_regular s (semantic_iff_real.mpr safe) i accept x y hy

/-- The language may depend on the start, accepting set and both real parameters. -/
def RealAllRegular (p : Table A Q) (qs : List Q) : Prop :=
  ∀ i (F : Q → Prop) (x y : ℝ), 0 < y →
    RealSeparates (fun w => (mean (p w i) (indicator F).val qs : ℝ)) x y

theorem realAllIff (s : System p qs d) : RealAllRegular p qs ↔ RealLeaktight p := by
  constructor
  · intro h
    apply semantic_iff_real.mp
    apply (allIff s).mp
    intro i F x y _ hy _
    exact h i F x y hy
  · exact fun safe => semantic_real_regular s safe

/-- One finite machine for all words and all entries at any given real accuracy.
No stochasticity or rationality is imposed on its output table. -/
def RealMatrixApprox (p : Table A Q) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ M : Machine A, ∃ out : M.Q → Q → Q → ℝ,
    ∀ w i j, |(p w i j : ℝ) - out (M.run w) i j| < t

theorem matrixApprox_iff_real : MatrixApprox p ↔ RealMatrixApprox p := by
  constructor <;> intro h t ht <;> obtain ⟨M,out,ok⟩ := h t ht <;>
    refine ⟨M,out,?_⟩ <;> intro w i j <;> have both := ok w i j
  · rw [abs_lt]; constructor <;> linarith [both.1,both.2]
  · rw [abs_lt] at both; constructor <;> linarith [both.1,both.2]






























theorem realMatrixIff (s : System p qs d) : RealMatrixApprox p ↔ RealLeaktight p :=
  matrixApprox_iff_real.symm.trans ((matrixIff s).trans semantic_iff_real)

end LT.Sem


/-! Infinite Ramsey lemma for pairs of natural numbers and finitely many colors. -/
namespace LT.Probe
open Filter

private theorem constantAlong {C : Type} [Finite C] (U : Ultrafilter ℕ) (g : ℕ → C) :
    ∃ v : C, ∀ᶠ n in (U : Filter ℕ), g n = v := by
  have all : ∀ᶠ n in (U : Filter ℕ), ∃ v, g n = v :=
    Eventually.of_forall (fun n => ⟨g n, rfl⟩)
  obtain ⟨v, hv⟩ := (frequently_exists (p := fun v n => g n = v)).mp all.frequently
  exact ⟨v, Ultrafilter.frequently_iff_eventually.mp hv⟩

theorem homo {C : Type} [Finite C] (c : ℕ → ℕ → C) :
    ∃ (f : ℕ → ℕ) (v : C), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = v := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F : Filter ℕ := U
  have hor : F ≤ atTop := Ultrafilter.of_le _
  choose d hd using fun i => constantAlong U (c i)
  obtain ⟨v, hv⟩ := constantAlong U d
  let S := {s : Set ℕ // s ∈ F}
  have pick (s : S) : ∃ k, k ∈ s.val ∧ d k = v :=
    ((show ∀ᶠ n in F, n ∈ s.val from s.property).and hv).exists
  choose f hf he using pick
  let step (s : S) : S :=
    ⟨{k | k ∈ s.val ∧ f s < k ∧ c (f s) k = v}, by
      have edge : ∀ᶠ k in F, c (f s) k = v := by
        rw [← he s]
        exact hd (f s)
      exact (show ∀ᶠ n in F, n ∈ s.val from s.property).and
        (((eventually_gt_atTop (f s)).filter_mono hor).and edge)⟩
  let g : ℕ → S := Nat.rec (motive := fun _ => S) ⟨Set.univ, univ_mem⟩ (fun _ s => step s)
  have shrink (n m : ℕ) (h : n ≤ m) : (g m).val ⊆ (g n).val := by
    induction h with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact fun _ hx => ih hx.1
  have good (i j : ℕ) (h : i < j) :
      f (g i) < f (g j) ∧ c (f (g i)) (f (g j)) = v :=
    (shrink (i+1) j h (hf (g j))).2
  exact ⟨fun n => f (g n), v, fun _ _ h => (good _ _ h).1, fun i j h => (good i j h).2⟩
end LT.Probe



/-! ### A single charge on an ordered pair, with a free clock and horizon advice -/
namespace LT.Probe
open LT.Lower LT.Sem LT.Inv LT.Closure Filter Topology
noncomputable section
variable {A Q S : Type}

def erase (x : List (Option A)) : List A := x.filterMap id

theorem eraseAppend (x y : List (Option A)) : erase (x ++ y) = erase x ++ erase y :=
  List.filterMap_append

theorem erasePad (n : Nat) : erase (List.replicate n (none : Option A)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact ih

theorem eraseMap (x : List A) : erase (x.map some) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change a :: erase (x.map some) = _
    rw [ih]

variable [Fintype Q] {p : Table A Q} {qs : List Q} {d : ℝ} {ε : ℝ}

/-- Before the first charge, the state update knows both the horizon
(via the choice of the entire machine) and the time. All queries must work.
The only remaining action after the first charge is to retain its answer. -/
def Live (p : Table A Q) (ε : ℝ) : Prop :=
  ∃ S : Type, Nonempty (Fintype S) ∧ ∀ H : ℕ,
    ∃ (run : List (Option A) → S) (step : ℕ → S → Option A → S)
      (read : ℕ → S → Q → Q → ℝ),
      (∀ x a, run (x ++ [a]) = step x.length (run x) a) ∧
      ∀ x, x.length ≤ H → ∀ i j, |(p (erase x) i j : ℝ) / Fintype.card Q -
        read x.length (run x) i j| ≤ ε

def Stable (f : List (Option A) → S) : Prop :=
  ∀ x y, x.length = y.length → f x = f y → ∀ z, f (x ++ z) = f (y ++ z)

/-- This weaker specification asks only about a probe at the terminal layer H. -/
def Terminal (p : Table A Q) (ε : ℝ) : Prop :=
  ∃ S : Type, Nonempty (Fintype S) ∧ ∀ H : ℕ,
    ∃ (run : List (Option A) → S) (read : S → Q → Q → ℝ), Stable run ∧
      ∀ x, x.length = H → ∀ i j, |(p (erase x) i j : ℝ) / Fintype.card Q -
        read (run x) i j| ≤ ε

theorem live_of_matrix (s : System p qs d) (ap : RealMatrixApprox p) (he : 0 < ε) :
    Live p ε := by
  classical
  let : Nonempty Q := ⟨s.start⟩
  have hq : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M,R,hR⟩ := ap _ (mul_pos he hq)
  refine ⟨M.Q, ⟨Fintype.ofList M.states M.full⟩, ?_⟩
  intro H
  refine ⟨fun x => M.run (erase x), fun _ z a => a.elim z (M.step z),
    fun _ z i j => R z i j / Fintype.card Q, ?_, ?_⟩
  · intro x a
    dsimp only
    rw [eraseAppend]
    unfold Machine.run
    rw [List.foldl_append]
    cases a <;> rfl
  · intro x _ i j
    rw [← sub_div, abs_div, abs_of_pos hq]
    exact ((div_lt_iff₀ hq).mpr (hR _ _ _)).le

theorem terminal_of_live (live : Live p ε) : Terminal p ε := by
  obtain ⟨S,fin,F⟩ := live
  refine ⟨S,fin,?_⟩
  intro H
  obtain ⟨run,step,read,h,g⟩ := F H
  refine ⟨run,read H,?_,?_⟩
  · intro x y len eq z
    induction z using List.reverseRecOn with
    | nil => simpa using eq
    | append_singleton z a ih =>
      rw [← List.append_assoc,← List.append_assoc,h,h,ih,List.length_append,
        List.length_append,len]
  · intro x hx i j
    simpa only [hx] using g x hx.le i j

def Near (p : Table A Q) (ε : ℝ) (u v : List A) : Prop :=
  ∀ r t, |(p u r t : ℝ) - p v r t| ≤ (ε+ε) * Fintype.card Q

theorem layers (s : System p qs d) (h : Terminal p ε) :
    ∃ S : Type, Nonempty (Fintype S) ∧ ∃ f : List (Option A) → S,
      Stable f ∧ ∀ x y, x.length = y.length → f x = f y → Near p ε (erase x) (erase y) := by
  classical
  obtain ⟨S,⟨fin⟩,allH⟩ := h
  let : Fintype A := Fintype.ofList s.alphabet s.finiteAlphabet
  let : Fintype S := fin
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  let : Nonempty Q := ⟨s.start⟩
  have hq : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  choose runs reads st good using allH
  obtain ⟨f,_,φ,mono,conv⟩ := isCompact_univ.tendsto_subseq
    (x := runs) (fun _ => Set.mem_univ _)
  have agree (x : List (Option A)) : ∀ᶠ n in atTop, runs (φ n) x = f x :=
    (tendsto_pi_nhds.mp conv x).eventually (isOpen_discrete {f x} |>.mem_nhds (Set.mem_singleton _))
  refine ⟨S,⟨fin⟩,f,?_,?_⟩
  · intro x y len eq z
    obtain ⟨n,hx,hy,hxz,hyz⟩ := ((agree x).and ((agree y).and
      ((agree (x++z)).and (agree (y++z))))).exists
    rw [← hxz,← hyz]
    exact st (φ n) x y len (by rw [hx,hy,eq]) z
  · intro x y len eq r t
    obtain ⟨n,hx,hy,hn⟩ := ((agree x).and ((agree y).and
      (eventually_ge_atTop x.length))).exists
    let z := List.replicate (φ n - x.length) (none : Option A)
    have lx : (x++z).length = φ n := by
      rw [List.length_append,List.length_replicate]
      exact Nat.add_sub_of_le (hn.trans (mono.id_le n))
    have ly : (y++z).length = φ n := by simpa only [List.length_append,len] using lx
    have same := st (φ n) x y len (by rw [hx,hy,eq]) z
    have a := good (φ n) (x++z) lx r t
    have b := good (φ n) (y++z) ly r t
    rw [same] at a
    simp only [eraseAppend,z,erasePad,List.append_nil] at a b
    apply (div_le_iff₀ hq).mp
    rw [← abs_of_pos hq, ← abs_div,sub_div]
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ _ _).trans (add_le_add a b)

/-- State transformation for a fixed start time and input segment. -/
private def act (f : List (Option A) → S) (m : ℕ) (z : List (Option A)) (u : S) : S := by
  classical
  exact if h : ∃ x, x.length = m ∧ f x = u then f (Classical.choose h ++ z) else u

private theorem act_ok {f : List (Option A) → S} (st : Stable f)
    (x z : List (Option A)) {m : ℕ} (hx : x.length = m) :
    f (x ++ z) = act f m z (f x) := by
  classical
  have h : ∃ y, y.length = m ∧ f y = f x := ⟨x,hx,rfl⟩
  simp only [act,dite_eq_left h]
  exact st x _ (hx.trans (Classical.choose_spec h).1.symm)
    (Classical.choose_spec h).2.symm z

/-- For one fixed word, homogenize both input and padding actions. A common
strictly later boundary is essential, even if two earlier records are equal. -/
theorem repeatClose [Fintype S] (f : List (Option A) → S) (st : Stable f)
    (small : ∀ x y, x.length = y.length → f x = f y → Near p ε (erase x) (erase y))
    (w : List A) : ∃ i : ℕ, 0 < i ∧ i ≤ (Finset.univ : Finset S).toList.length+1 ∧
      ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ Near p ε (blocks w i) (blocks w j) := by
  classical
  let time (i : Nat) := i * w.length
  let pad (k : Nat) := List.replicate k (none : Option A)
  let addW (a b : Nat) := w.map some ++ pad (time b - (time a + w.length))
  let stay (a b : Nat) := pad (time b - time a)
  let col (a b : Nat) := (act f (time a) (addW a b), act f (time a) (stay a b))
  obtain ⟨φ,uv,incr,co⟩ := homo col
  let T (k : Nat) := time (φ k)
  have room (i j : Nat) (h : i < j) : T i + w.length ≤ T j := by
    have a := Nat.mul_le_mul_right w.length (show φ i+1 ≤ φ j from incr h)
    simpa only [Nat.succ_mul, Nat.add_mul, one_mul] using a
  let x : ℕ → List (Option A) := Nat.rec (motive := fun _ => List (Option A))
    (pad (T 0)) (fun i y => y ++ addW (φ i) (φ (i+1)))
  have sx (i : Nat) : x (i+1) = x i ++ addW (φ i) (φ (i+1)) := rfl
  have len (i : Nat) : (x i).length = T i := by
    induction i with
    | zero => exact List.length_replicate
    | succ i ih =>
      rw [sx,List.length_append,ih]
      simp only [addW,pad,List.length_append,List.length_map,List.length_replicate,← Nat.add_assoc]
      exact Nat.add_sub_of_le (room i (i+1) (Nat.lt_succ_self _))
  have er (i : Nat) : erase (x i) = blocks w i := by
    induction i with
    | zero => exact erasePad (T 0)
    | succ i ih =>
      rw [sx,eraseAppend,ih,LT.Inv.blockSnoc]
      simp only [addW,pad,eraseAppend,eraseMap,erasePad,List.append_nil]
  let M : Machine Unit := ⟨S,Finset.univ.toList,by simp, f (x 0), fun s _ => uv.1 s⟩
  have sim (i : Nat) : f (x i) = M.run (blocks [()] i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [sx,act_ok st _ _ (len i),ih,LT.Inv.blockSnoc]
      have eq := congrArg Prod.fst (co i (i+1) (Nat.lt_succ_self _))
      change act f (time (φ i)) (addW (φ i) (φ (i+1))) = uv.1 at eq
      unfold T
      rw [eq]
      simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
  let endAt (i k : Nat) := x i ++ stay (φ i) (φ k)
  have final (i k : Nat) (hik : i < k) : (endAt i k).length = T k ∧
      f (endAt i k) = uv.2 (f (x i)) ∧ erase (endAt i k) = blocks w i := by
    refine ⟨?_,?_,?_⟩
    · simp only [endAt,stay,pad,List.length_append,len,List.length_replicate]
      exact Nat.add_sub_of_le ((Nat.le_add_right _ _).trans (room i k hik))
    · have eq := congrArg Prod.snd (co i k hik)
      change act f (time (φ i)) (stay (φ i) (φ k)) = uv.2 at eq
      exact (act_ok st _ _ (len i)).trans (congrFun eq _)
    · simp only [endAt,stay,pad,eraseAppend,er,erasePad,List.append_nil]
  obtain ⟨i,hi,le,late⟩ := returnPowers M [()]
  refine ⟨i,hi,le,?_⟩
  intro N
  obtain ⟨j,hj,same⟩ := late N
  let k := i+j+1
  obtain ⟨li,si,ei⟩ := final i k (by unfold k; omega)
  obtain ⟨lj,sj,ej⟩ := final j k (by unfold k; omega)
  refine ⟨j,hj,?_⟩
  rw [← ei,← ej]
  exact small _ _ (li.trans lj.symm) (by rw [si,sj,sim i,sim j,same])

/-- The fixed probe accuracy only has to satisfy 8 ε d² < 1. -/
theorem gap_of_terminal (s : System p qs d) (h : Terminal p ε)
    (budget : 8 * ε * (Fintype.card Q : ℝ)^2 < 1) : Spec.UniformGap p := by
  classical
  let : Nonempty Q := ⟨s.start⟩
  have hq : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨S,⟨fin⟩,f,st,small⟩ := layers s h
  let : Fintype S := fin
  apply Spec.gapAt p (wp p) (Spec.eigPowers p (wp p) one (step s))
  refine ⟨(Finset.univ : Finset S).toList.length+1, ?_⟩
  intro w
  obtain ⟨i,hi,le,late⟩ := repeatClose f st small w
  refine ⟨i,hi,le,?_⟩
  intro N
  obtain ⟨j,hj,near⟩ := late N
  refine ⟨j,hj,fun r t => (near r t).trans_lt ?_⟩
  apply (lt_div_iff₀ hq).mpr
  linarith only [budget]

theorem liveIff (s : System p qs d) (pos : 0 < ε)
    (budget : 8 * ε * (Fintype.card Q : ℝ)^2 < 1) :
    Live p ε ↔ RealLeaktight p := by
  constructor
  · exact fun h => semantic_iff_real.mp (gapReverse s
      (gap_of_terminal s (terminal_of_live h) budget))
  · exact fun h => live_of_matrix s ((realMatrixIff s).mpr h) pos

/-- Full single-charge alphabet. Ordinary events include padding. -/
abbrev Event (A Q : Type) := Option A ⊕ (Q × Q)
def pre (Q : Type) (x : List (Option A)) : List (Event A Q) := x.map Sum.inl

/-- A bounded register for every horizon, with free time-dependent transitions.
Before a query the bill is zero. After the first query it stays fixed,
including after further queries. The initial register is run []. -/
def SingleCharge (p : Table A Q) (ε : ℝ) : Prop :=
  ∃ S : Type, Nonempty (Fintype S) ∧ ∀ H : ℕ,
    ∃ (run : List (Event A Q) → S) (step : ℕ → S → Event A Q → S)
      (read : ℕ → S → ℝ),
      (∀ x a, run (x ++ [a]) = step x.length (run x) a) ∧
      (∀ x, x.length ≤ H → |read x.length (run (pre Q x))| ≤ ε) ∧
      ∀ x i j z, x.length + 1 + z.length ≤ H →
        |(p (erase x) i j : ℝ) / Fintype.card Q -
          read (x.length + 1 + z.length) (run (pre Q x ++ Sum.inr (i,j) :: z))| ≤ ε

theorem terminal_of_single (h : SingleCharge p ε) : Terminal p ε := by
  obtain ⟨S,fin,allH⟩ := h
  refine ⟨S,fin,?_⟩
  intro H
  obtain ⟨run,update,read,snoc,_,good⟩ := allH (H+1)
  refine ⟨fun x => run (pre Q x),fun u i j => read (H+1) (update H u (Sum.inr (i,j))),?_,?_⟩
  · intro x y len eq z
    induction z using List.reverseRecOn with
    | nil => simpa using eq
    | append_singleton z a ih =>
      have lift (u : List (Option A)) :
          run (pre Q (u++[a])) = update u.length (run (pre Q u)) (Sum.inl a) := by
        simp only [pre,List.map_append,List.map_cons,List.map_nil,snoc,List.length_map]
      dsimp only at ih ⊢
      rw [← List.append_assoc,← List.append_assoc,lift,lift,ih,List.length_append,List.length_append,len]
  · intro x hx i j
    have b := good x i j [] (by simp [hx])
    rw [snoc] at b
    simpa only [pre, List.length_map, List.length_nil, Nat.add_zero,hx] using b

theorem single_of_matrix (s : System p qs d) (ap : RealMatrixApprox p) (he : 0 < ε) :
    SingleCharge p ε := by
  classical
  let : Nonempty Q := ⟨s.start⟩
  have hq : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M,R,hR⟩ := ap _ (mul_pos he hq)
  let : Fintype M.Q := Fintype.ofList M.states M.full
  let Store := M.Q ⊕ (M.Q × Q × Q)
  let upd : Store → Event A Q → Store
    | .inl u, .inl a => .inl (a.elim u (M.step u))
    | .inl u, .inr ij => .inr (u,ij)
    | .inr z, _ => .inr z
  let out : Store → ℝ
    | .inl _ => 0
    | .inr (u,i,j) => R u i j / Fintype.card Q
  let run := fun x : List (Event A Q) => x.foldl upd (.inl M.init)
  have before (x : List (Option A)) : run (pre Q x) = .inl (M.run (erase x)) := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x a ih =>
      have stepX : run (pre Q (x++[a])) = upd (run (pre Q x)) (.inl a) := by
        simp only [run,pre,List.map_append,List.map_cons,List.map_nil,List.foldl_append,
          List.foldl_cons,List.foldl_nil]
      rw [stepX,ih,eraseAppend]
      unfold Machine.run
      rw [List.foldl_append]
      cases a <;> rfl
  have frozen (z : List (Event A Q)) (v : M.Q × Q × Q) : z.foldl upd (.inr v) = .inr v := by
    induction z with
    | nil => rfl
    | cons a z ih => exact ih
  refine ⟨Store, ⟨by unfold Store; infer_instance⟩,fun H =>
    ⟨run, fun _ => upd,fun _ => out,?_,?_,?_⟩⟩
  · intro x a
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  · intro x _
    rw [before]
    exact (abs_zero : |(0:ℝ)| = 0).le.trans he.le
  · intro x i j z _
    have after : run (pre Q x ++ Sum.inr (i,j) :: z) = .inr (M.run (erase x),i,j) := by
      unfold run
      rw [List.foldl_append,List.foldl_cons]
      change z.foldl upd (upd (run (pre Q x)) (.inr (i,j))) = _
      rw [before]
      exact frozen _ _
    rw [after]
    change |(p (erase x) i j : ℝ) / Fintype.card Q - R (M.run (erase x)) i j / Fintype.card Q| ≤ ε
    rw [← sub_div,abs_div,abs_of_pos hq]
    exact ((div_lt_iff₀ hq).mpr (hR _ _ _)).le

theorem singleIff (s : System p qs d) (pos : 0 < ε)
    (budget : 8 * ε * (Fintype.card Q : ℝ)^2 < 1) :
    SingleCharge p ε ↔ RealLeaktight p :=
  ⟨fun h => semantic_iff_real.mp (gapReverse s
    (gap_of_terminal s (terminal_of_single h) budget)),
    fun h => single_of_matrix s ((realMatrixIff s).mpr h) pos⟩

theorem probe82 (s : System p qs d) (pos : 0 < ε)
    (le : ε ≤ 1/(256 * (Fintype.card Q : ℝ)^2)) :
    SingleCharge p ε ↔ RealLeaktight p := by
  let : Nonempty Q := ⟨s.start⟩
  have hq : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<256) (pow_pos hq 2))).mp le
  apply singleIff s pos
  linarith only [h]

end
end LT.Probe

namespace LT.Bundle
open LT.Lower LT.Sem LT.Closure LT.Probe
variable {A Q : Type} [Fintype Q] {p : Table A Q} {qs : List Q} {d : ℝ}

def SpectralGap (p : Table A Q) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ (w : List A) (z : ℂ) (v : Q → ℂ),
    v ≠ 0 → (∀ i, ∑ j, (p w i j : ℂ) * v j = z * v i) →
    ‖z‖ = 1 ∨ ‖z‖ ≤ 1 - γ

theorem disk (s : System p qs d) (w : List A) (z : ℂ) (v : Q → ℂ) (hv : v ≠ 0)
    (eig : ∀ i, ∑ j, (p w i j : ℂ) * v j = z * v i) : ‖z‖ ≤ 1 := by
  classical
  let : Nonempty Q := ⟨s.start⟩
  obtain ⟨r,hr,allr⟩ := Spec.maxComponent v hv
  have total : ∑ j, p w r j = 1 := by
    have full : qs.toFinset = Finset.univ := by ext x; simp [s.full x]
    have m (xs : List Q) : mean (p w r) (fun _ => 1) xs = mass (p w r) xs := by
      induction xs with
      | nil => rfl
      | cons i is ih => rw [mean,mass,ih,mul_one]
    have u := m qs
    rw [explicitMean _ s.nodup, full, s.unitMass] at u
    simpa only [mul_one] using u
  have totalR : ∑ j, (p w r j : ℝ) = 1 := by exact_mod_cast total
  apply le_of_mul_le_mul_right _ hr
  rw [one_mul,← Complex.norm_mul,← eig]
  calc
    _ ≤ ∑ j, ‖(p w r j : ℂ) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, (p w r j : ℝ) * ‖v r‖ := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have nn : (0:ℝ) ≤ p w r j := by exact_mod_cast s.nn w r j
      rw [Complex.norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (allr j) nn
    _ = ‖v r‖ := by rw [← Finset.sum_mul,totalR,one_mul]

theorem spectralIff (s : System p qs d) : SpectralGap p ↔ RealLeaktight p := by
  rw [← semantic_iff_real,← gapIff s]
  constructor
  · rintro ⟨γ,pos,h⟩
    exact ⟨γ,pos,fun w z v hv ev lt => (h w z v hv ev).resolve_left lt.ne⟩
  · rintro ⟨γ,pos,h⟩
    refine ⟨γ,pos,?_⟩
    intro w z v hv ev
    rcases (disk s w z v hv ev).eq_or_lt with eq | lt
    · exact Or.inl eq
    · exact Or.inr (h w z v hv ev lt)

/-- Each equivalence concerns the same fixed finite real transition system.
The tolerance in the probe task is fixed before the horizon is chosen. -/
theorem fourWay (s : System p qs d) (ε : ℝ) (pos : 0 < ε)
    (le : ε ≤ 1/(256 * (Fintype.card Q : ℝ)^2)) :
    (RealLeaktight p ↔ SpectralGap p) ∧
    (SpectralGap p ↔ RealMatrixApprox p) ∧
    (RealMatrixApprox p ↔ SingleCharge p ε) ∧
    (SingleCharge p ε ↔ RealLeaktight p) :=
  ⟨(spectralIff s).symm, (spectralIff s).trans (realMatrixIff s).symm,
    (realMatrixIff s).trans (probe82 s pos le).symm, probe82 s pos le⟩

theorem omegaRealIff [DecidableEq Q] (s : System p qs d) :
    ContinuousOmega p ↔ RealLeaktight p := (omegaIff s).trans semantic_iff_real

end LT.Bundle

/-! ### Starting directly from a finite family of real stochastic generators -/
namespace LT.Input
open LT.Closure LT.Sem
noncomputable section

private theorem floorOn {I : Type} (a : I → ℝ) (l : List I) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ i ∈ l, 0 < a i → d ≤ a i := by
  induction l with
  | nil => exact ⟨1, by norm_num,le_rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨d,hd,one,good⟩ := ih
    by_cases hi : 0 < a i
    · refine ⟨min d (a i),lt_min hd hi,(min_le_left _ _).trans one,?_⟩
      intro j hj h
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (good j hmem h)
    · refine ⟨d,hd,one,?_⟩
      intro j hj h
      rcases List.mem_cons.mp hj with rfl | hmem
      · contradiction
      · exact good j hmem h

variable {A Q : Type} [Fintype Q] [DecidableEq Q] (P : A → Matrix Q Q ℝ)

def table (w : List A) (i j : Q) : ℝ := (w.map P).prod i j

def Stochastic : Prop := (∀ a i j, 0 ≤ P a i j) ∧ (∀ a i, ∑ j, P a i j = 1)

theorem row (h : Stochastic P) (w : List A) (i : Q) :
    (∀ j, 0 ≤ table P w i j) ∧ (∑ j, table P w i j) = 1 := by
  induction w generalizing i with
  | nil =>
    constructor
    · intro j
      simp only [table,List.map_nil,List.prod_nil,Matrix.one_apply]
      split <;> norm_num
    · simp [table, Matrix.one_apply]
  | cons a w ih =>
    have e (j : Q) : table P (a::w) i j = ∑ k, P a i k * table P w k j := by
      simp only [table,List.map_cons,List.prod_cons,Matrix.mul_apply]
    constructor
    · intro j
      rw [e]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (h.1 a i k) ((ih k).1 j))
    · simp only [e]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,fun k => (ih k).2,mul_one]
      exact h.2 a i

def states (Q : Type) [Fintype Q] := (Finset.univ : Finset Q).toList

omit [DecidableEq Q] in
theorem meanSum (a b : Q → ℝ) : mean a b (states Q) = ∑ i, a i * b i := by
  classical
  unfold states
  rw [explicitMean _ (Finset.nodup_toList _), Finset.toList_toFinset]

variable [Fintype A] [Nonempty Q]

theorem supplies (h : Stochastic P) :
    ∃ d, Nonempty (System (table P) (states Q) d) := by
  classical
  let z : Option A × Q × Q → ℝ :=
    fun b => table P b.1.toList b.2.1 b.2.2
  obtain ⟨d,pos,small,hz⟩ := floorOn z Finset.univ.toList
  refine ⟨d,⟨{
    full := ?_
    nn := fun w i => (row P h w i).1
    unitMass := ?_
    prod := ?_
    pos := pos
    small := small
    leaf := ?_
    nodup := Finset.nodup_toList _
    start := Classical.choice (inferInstance : Nonempty Q)
    unit := ?_
    alphabet := Finset.univ.toList
    finiteAlphabet := ?_ }⟩⟩
  · simp [states]
  · intro w i
    have e (xs : List Q) :
        mass (table P w i) xs = mean (table P w i) (fun _ => 1) xs := by
      induction xs with
      | nil => rfl
      | cons k xs ih => rw [mass,mean,mul_one,ih]
    rw [e,meanSum]
    simpa only [mul_one] using (row P h w i).2
  · intro x y i j
    rw [meanSum]
    simp only [table,List.map_append,List.prod_append,Matrix.mul_apply]
  · intro w hw i j
    cases w with
    | nil => exact hz (none,i,j) (by simp)
    | cons a w =>
      have en : w = [] := by simpa using hw
      subst w
      exact hz (some a,i,j) (by simp)
  · intro f i
    rw [meanSum]
    simp [table,Matrix.one_apply]
  · simp

theorem fourWay (h : Stochastic P) (ε : ℝ) (pos : 0 < ε)
    (le : ε ≤ 1/(256 * (Fintype.card Q : ℝ)^2)) :
    (RealLeaktight (table P) ↔ Bundle.SpectralGap (table P)) ∧
    (Bundle.SpectralGap (table P) ↔ RealMatrixApprox (table P)) ∧
    (RealMatrixApprox (table P) ↔ Probe.SingleCharge (table P) ε) ∧
    (Probe.SingleCharge (table P) ε ↔ RealLeaktight (table P)) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P h
  exact Bundle.fourWay s ε pos le

theorem omegaIff (h : Stochastic P) :
    ContinuousOmega (table P) ↔ RealLeaktight (table P) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P h
  exact Bundle.omegaRealIff s

/-- Gap separation in the original single-start, single-acceptance-set direction. -/
theorem csl (h : Stochastic P) (safe : RealLeaktight (table P))
    (i : Q) (F : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    RealSeparates (fun w => ((∑ j, table P w i j * (indicator F).val j : ℝ) : ℝ)) x y := by
  obtain ⟨_,⟨s⟩⟩ := supplies P h
  simpa only [meanSum] using semantic_real_regular s safe i F x y hy

end
end LT.Input



namespace LT.Count

open Finset

def ones (x : List Bool) : ℕ := (x.filter id).length

theorem ones_nil : ones [] = 0 := rfl

theorem ones_append (x y : List Bool) : ones (x ++ y) = ones x + ones y := by
  simp only [ones,List.filter_append,List.length_append]

theorem ones_replicate_false (k : ℕ) : ones (List.replicate k false) = 0 := by
  simp [ones]

theorem ones_replicate_true (k : ℕ) : ones (List.replicate k true) = k := by
  simp [ones]

variable {S : Type} (run : List Bool → S)

private def spans (t x y : ℕ) : Prop :=
  ∃ a b : List Bool, a.length = t ∧ b.length = t ∧ run a = run b ∧
    ones a = y ∧ ones b ≤ x

/-- Largest count that shares a record with a count at most x. -/
private noncomputable def top (t x : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (spans run t x) t

private theorem spansSelf (t x : ℕ) (hx : x ≤ t) : spans run t x x := by
  let a := List.replicate x true ++ List.replicate (t-x) false
  have len : a.length = t := by simp [a, Nat.add_sub_of_le hx]
  have count : ones a = x := by
    simp only [a,ones_append,ones_replicate_true,ones_replicate_false,Nat.add_zero]
  exact ⟨a,a,len,len,rfl,count,count.le⟩

private theorem attains (t x : ℕ) (hx : x ≤ t) : spans run t x (top run t x) := by
  classical
  exact Nat.findGreatest_spec hx (spansSelf run t x hx)

private theorem boundTop {t x y : ℕ} (h : spans run t x y) : y ≤ top run t x := by
  classical
  apply Nat.le_findGreatest _ h
  obtain ⟨a,_,ha,_,_,ac,_⟩ := h
  rw [←ac,←ha]
  exact List.length_filter_le _ _

variable (stable : ∀ x y, x.length = y.length → run x = run y →
    ∀ z, run (x ++ z) = run (y ++ z))

include stable in
private theorem shift {t x y : ℕ} (h : spans run t x y) (c : Bool) :
    spans run (t+1) (x + ones [c]) (y + ones [c]) := by
  obtain ⟨a,b,ha,hb,eq,ac,bc⟩ := h
  let z := [c]
  refine ⟨a++z,b++z,by simp [z,ha],by simp [z,hb],
    stable a b (ha.trans hb.symm) eq z,?_,?_⟩
  · rw [ones_append,ac]
  · rw [ones_append]
    exact Nat.add_le_add_right bc _

include stable in
private theorem grow (t x : ℕ) (hx : x ≤ t) : top run t x ≤ top run (t+1) x := by
  have h := shift run stable (attains run t x hx) false
  exact boundTop run h

include stable in
private theorem forces (t x : ℕ) (flat : top run t x = top run (t+1) x)
    (a b : List Bool) (ha : a.length = t) (hb : b.length = t)
    (eq : run a = run b) (ac : ones a = top run t x) : x ≤ ones b := by
  by_contra! small
  have h : spans run t (ones b) (top run t x) := ⟨a,b,ha,hb,eq,ac,le_rfl⟩
  have e : spans run (t+1) (ones b + 1) (top run t x + 1) := shift run stable h true
  have e' : spans run (t+1) x (top run t x+1) := by
    obtain ⟨u,v,hu,hv,uv,uc,vc⟩ := e
    exact ⟨u,v,hu,hv,uv,uc,vc.trans small⟩
  have := boundTop run e'
  omega

variable [Fintype S]

include stable in
private theorem fewFlat (m t : ℕ) (hmt : m ≤ t) :
    #{x ∈ range (m+1) | top run t x = top run (t+1) x} ≤ Fintype.card S := by
  classical
  have pick (x : ℕ) : spans run t (min x m) (top run t (min x m)) :=
    attains run t _ ((min_le_right _ _).trans hmt)
  choose a b ha hb eq ac bc using pick
  let U := {x ∈ range (m+1) | top run t x = top run (t+1) x}
  have mono (x y : ℕ) (hx : x ∈ U) (same : run (a x) = run (a y)) : x ≤ y := by
    obtain ⟨hm,flat⟩ := mem_filter.mp hx
    have xm : min x m = x := min_eq_left (Nat.le_of_lt_succ (mem_range.mp hm))
    have ax := ac x
    rw [xm] at ax
    exact (forces run stable t x flat _ _ (ha x) (hb y) (same.trans (eq y)) ax).trans
      ((bc y).trans (min_le_left _ _))
  rw [← card_univ]
  exact card_le_card_of_injOn (fun x => run (a x)) (fun _ _ => mem_univ _)
    (fun x hx y hy same => le_antisymm (mono x y hx same) (mono y x hy same.symm))

private noncomputable def total (m t : ℕ) : ℕ := ∑ x ∈ range (m+1), top run t x

include stable in
private theorem gain (m t : ℕ) (hmt : m ≤ t) :
    total run m t + (m+1) ≤ total run m (t+1) + Fintype.card S := by
  have step (x : ℕ) (hx : x ∈ range (m+1)) : top run t x + 1 ≤ top run (t+1) x +
      (if top run t x = top run (t+1) x then 1 else 0) := by
    have h := grow run stable t x ((Nat.le_of_lt_succ (mem_range.mp hx)).trans hmt)
    split <;> omega
  have h := Finset.sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,Finset.sum_ite] at h
  have f₁ (s : Finset ℕ) : (∑ _ ∈ s, (1:ℕ)) = s.card :=
    (Finset.sum_const_nat (m := 1) (fun _ _ => rfl)).trans (Nat.mul_one _)
  rw [f₁,card_range,f₁,sum_const_zero,add_zero] at h
  exact h.trans (Nat.add_le_add_left (fewFlat run stable m t hmt) _)

include stable in
private theorem gains (m L : ℕ) :
    total run m m + L*(m+1) ≤ total run m (m+L) + L*Fintype.card S := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h := gain run stable m (m+L) (Nat.le_add_right _ _)
    rw [Nat.add_succ m L,Nat.succ_eq_add_one (m+L),Nat.succ_mul,Nat.succ_mul]
    omega

include stable in
/-- At a fixed length T, even time-dependent record transitions require
at least T/4 records when each terminal record has count diameter < T/4. -/
theorem lower4 (T : ℕ)
    (narrow : ∀ x y, x.length = T → y.length = T → run x = run y →
      4 * (ones x - ones y) < T) : T ≤ 4 * Fintype.card S := by
  let m := T/2
  let L := T-m
  have mt : m ≤ T := by unfold m; omega
  have e : m + L = T := Nat.add_sub_of_le mt
  have first := gains run stable m L
  rw [e] at first
  have last : total run m T ≤ total run m m + (m+1)*(T/4) := by
    have bound (x : ℕ) (hx : x ∈ range (m+1)) : top run T x ≤ top run m x + T/4 := by
      have xm := Nat.le_of_lt_succ (mem_range.mp hx)
      have start := boundTop run (spansSelf run m x xm)
      obtain ⟨a,b,ha,hb,eq,ac,bc⟩ := attains run T x (xm.trans mt)
      have small := narrow a b ha hb eq
      omega
    have h := Finset.sum_le_sum bound
    rw [sum_add_distrib,Finset.sum_const_nat (m := T/4) (f := fun _ : ℕ => T/4) (fun _ _ => rfl),card_range] at h
    exact h
  by_cases pos : 0 < L
  · have k : 2*(T/4) ≤ L := by unfold L m; omega
    have x := Nat.mul_le_mul_left (m+1) k
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_comm _ L] at x
    have y : L*(m+1) ≤ L*(2 * Fintype.card S) := by
      rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]
      omega
    have z := Nat.le_of_mul_le_mul_left y pos
    unfold m at z
    omega
  · unfold L m at pos
    omega

theorem lower (T : ℕ) (f : List Bool → S)
    (st : ∀ x y, x.length = y.length → f x = f y → ∀ z, f (x ++ z) = f (y ++ z))
    (narrow : ∀ x y, x.length = T → y.length = T → f x = f y →
      4 * (ones x - ones y) < T) : T ≤ 16 * Fintype.card S := by
  have := lower4 f st T narrow
  omega

theorem lower_bits (T : ℕ) (f : List Bool → S)
    (st : ∀ x y, x.length = y.length → f x = f y → ∀ z, f (x ++ z) = f (y ++ z))
    (narrow : ∀ x y, x.length = T → y.length = T → f x = f y →
      4 * (ones x - ones y) < T)
    (b : ℕ) (hb : Fintype.card S ≤ 2^b) : Nat.log 2 T ≤ b+2 := by
  have t : T ≤ 2^(b+2) := by
    rw [pow_add,Nat.mul_comm]
    exact (lower4 f st T narrow).trans (Nat.mul_le_mul_left _ hb)
  exact (Nat.log_monotone t).trans (Nat.log_pow (by decide : 1 < 2) _).le

end LT.Count

namespace LT.QSpec

/-- This finite estimate need not assume that the eigenvalue lies in the unit disk. -/
theorem drift (z : ℂ) (T : ℕ) (hi : T * ‖1-z‖ ≤ (1:ℝ)/4)
    (n : ℕ) (hn : n ≤ T) : ‖1-z^n‖ ≤ (4:ℝ)/3 * n * ‖1-z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (Nat.le_of_succ_le hn)
    have up := (mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ T by exact_mod_cast Nat.le_of_succ_le hn) (norm_nonneg (1-z))).trans hi
    have bound : ‖z^n‖ ≤ (4:ℝ)/3 := by
      have u := norm_sub_norm_le (z^n) 1
      rw [norm_sub_rev] at u
      have one : ‖(1:ℂ)‖ = (1:ℝ) := by simp
      rw [one] at u
      linarith only [h,up,u]
    rw [show 1 - z^(n+1) = (1-z^n) + z^n * (1-z) by ring]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_mul, Nat.cast_succ]
    linarith only [h,mul_le_mul_of_nonneg_right bound (norm_nonneg (1-z))]

theorem linearError (z : ℂ) (T : ℕ) (hi : T * ‖1-z‖ ≤ (1:ℝ)/4)
    (a n : ℕ) (hn : a+n ≤ T) :
    ‖(n:ℂ)*(1-z) - (z^a-z^(a+n))‖ ≤ (n:ℝ)*‖1-z‖/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : a+n ≤ T := by omega
    have h := ih le
    have e := drift z T hi (a+n) le
    have u := (mul_le_mul_of_nonneg_right
      (show ((a+n:ℕ):ℝ) ≤ T by exact_mod_cast le) (norm_nonneg (1-z))).trans hi
    have b : ‖1-z^(a+n)‖ ≤ (1:ℝ)/3 := by linarith only [e,u]
    rw [Nat.cast_succ, Nat.cast_succ, Nat.add_succ, pow_succ,
      show ((n:ℂ)+1)*(1-z) - (z^a-z^(a+n)*z) =
        (n*(1-z) - (z^a-z^(a+n))) + (1-z^(a+n))*(1-z) by ring]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_mul]
    linarith only [h,mul_le_mul_of_nonneg_right b (norm_nonneg (1-z))]

theorem scalarSep (z : ℂ) (T : ℕ) (lo : (1:ℝ)/5 ≤ T * ‖1-z‖)
    (hi : T * ‖1-z‖ ≤ (1:ℝ)/4) (a b : ℕ) (hb : b ≤ T)
    (gap : T ≤ 4 * (b-a)) (pos : 0 < T) : (1:ℝ)/30 ≤ ‖z^a-z^b‖ := by
  have ab : a+(b-a) = b := by omega
  have l := linearError z T hi a (b-a) (by omega)
  rw [ab] at l
  have v := norm_sub_norm_le (((b-a:ℕ):ℂ)*(1-z)) (z^a-z^b)
  rw [Complex.norm_mul,Complex.norm_natCast] at v
  have g : (T:ℝ) ≤ 4*((b-a:ℕ):ℝ) := by exact_mod_cast gap
  linarith only [l, v,lo,mul_le_mul_of_nonneg_right g (norm_nonneg (1-z))]

theorem radialSep (z : ℂ) (hz : ‖z‖ < 1) (T : ℕ) (lo : (1:ℝ)/5 ≤ T * (1-‖z‖))
    (hi : T * (1-‖z‖) ≤ (1:ℝ)/4) (a b : ℕ) (hb : b ≤ T)
    (gap : T ≤ 4 * (b-a)) (pos : 0 < T) : (1:ℝ)/30 ≤ ‖z^a-z^b‖ := by
  have dec : 0 ≤ 1-‖z‖ := sub_nonneg.mpr hz.le
  have bound (k : ℕ) (hk : k ≤ T) : (3:ℝ)/4 ≤ ‖z‖^k := by
    have a := one_add_mul_le_pow (show -2 ≤ ‖z‖ - 1 by linarith [norm_nonneg z]) k
    rw [add_sub_cancel] at a
    have b' := (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ T by exact_mod_cast hk) dec).trans hi
    linarith only [a,b']
  have telesc (n : ℕ) (hn : a+n ≤ T) :
      (n:ℝ)*(1-‖z‖)*(3/4) ≤ ‖z‖^a - ‖z‖^(a+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le : a+n ≤ T := by omega
      have h := mul_le_mul_of_nonneg_left (bound (a+n) le) dec
      rw [← Nat.add_assoc a n 1, pow_succ, Nat.cast_succ]
      linarith only [h, ih le]
  have up := norm_sub_norm_le (z^a) (z^b)
  rw [Complex.norm_pow, Complex.norm_pow] at up
  have u := telesc (b-a) (by omega)
  rw [show a + (b-a) = b by omega] at u
  have g : (T:ℝ) ≤ 4*((b-a:ℕ):ℝ) := by exact_mod_cast gap
  linarith only [u, up, lo, mul_le_mul_of_nonneg_right g dec]

theorem chooseT (N : ℕ) (d : ℝ) (pos : 0 < d) (small : d ≤ 1/(4*((N:ℝ)+5))) :
    ∃ T : ℕ, N ≤ T ∧ 0 < T ∧ (1:ℝ)/5 ≤ T*d ∧ T*d ≤ (1:ℝ)/4 := by
  let T := ⌊((1:ℝ)/4)/d⌋₊
  have h : d*(4*((N:ℝ)+5)) ≤ 1 := (le_div_iff₀ (by positivity)).mp small
  have nd : 0 ≤ (N:ℝ)*d := mul_nonneg (Nat.cast_nonneg N) pos.le
  have lo : (1:ℝ)/4 < ((T:ℝ)+1)*d := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have hi : (T:ℝ)*d ≤ (1:ℝ)/4 := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have hN : (N:ℝ)+1 ≤ T := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [h,lo,pos]
  have nn : N+1 ≤ T := by exact_mod_cast hN
  exact ⟨T, by omega, by omega, by linarith only [lo,h,nd], hi⟩

variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

omit [Nonempty Q] in
theorem powers (X : Matrix Q Q ℝ) (z : ℂ) (v : Q → ℂ)
    (eig : ∀ i, ∑ j, (X i j : ℂ) * v j = z * v i) (n : ℕ) (i : Q) :
    ∑ j, ((X^n) i j : ℂ) * v j = z^n * v i := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply,apply_ite (fun q : ℝ => (q:ℂ))]
  | succ n ih =>
    have rep (j : Q) : ((X^(n+1)) i j : ℂ) =
        ∑ k, (X i k : ℂ) * ((X^n) k j : ℂ) := by
      rw [pow_succ', Matrix.mul_apply]
      change (Complex.ofRealHom) (∑ k, X i k * (X^n) k j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun _ _ => Complex.ofReal_mul _ _)
    calc
      _ = ∑ j, ∑ k, (X i k : ℂ) * (((X^n) k j : ℂ) * v j) := by
        simp only [rep, Finset.sum_mul, mul_assoc]
      _ = ∑ k, (X i k : ℂ) * (z^n * v k) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ih]
      _ = z^n * (∑ k, (X i k : ℂ) * v k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = z^(n+1) * v i := by rw [eig, pow_succ, mul_assoc]

omit [DecidableEq Q] in
private theorem maxComponent (v : Q → ℂ) (hv : v ≠ 0) :
    ∃ r, 0 < ‖v r‖ ∧ ∀ j, ‖v j‖ ≤ ‖v r‖ := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    Finset.univ_nonempty
  have bound (j : Q) := hr j (Finset.mem_univ _)
  refine ⟨r, ?_, bound⟩
  by_contra! hn
  apply hv
  funext j
  exact norm_eq_zero.mp (le_antisymm ((bound j).trans hn) (norm_nonneg _))

omit [DecidableEq Q] in
private theorem entryWitness (A B : Q → Q → ℂ) (u w : ℂ)
    (v : Q → ℂ) (hv : v ≠ 0) (ha : ∀ i, ∑ j, A i j * v j = u * v i)
    (hb : ∀ i, ∑ j, B i j * v j = w * v i) (lo : (1:ℝ)/30 ≤ ‖u-w‖) :
    ∃ i j, 1/(32*(Fintype.card Q : ℝ)) ≤ ‖A i j - B i j‖ := by
  obtain ⟨r,pos,bound⟩ := maxComponent v hv
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  let t := 1/(32*(Fintype.card Q : ℝ))
  by_contra! small
  have e : ‖u-w‖ ≤ Fintype.card Q * t := by
    apply le_of_mul_le_mul_right _ pos
    rw [← Complex.norm_mul, sub_mul, ← ha, ← hb, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have part (j : Q) : ‖A r j * v j - B r j * v j‖ ≤ t * ‖v r‖ := by
      rw [← sub_mul, Complex.norm_mul]
      exact mul_le_mul (small r j).le (bound j) (norm_nonneg _) (by unfold t; positivity)
    exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => part j)).trans
      (by rw [Finset.card_univ, nsmul_eq_mul, mul_assoc])
  have eq : Fintype.card Q * t = (1:ℝ)/32 := by
    unfold t
    rw [← mul_div_assoc, mul_one]
    apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
    ring
  rw [eq] at e
  linarith only [e,lo]

theorem separate (X : Matrix Q Q ℝ) (z : ℂ) (v : Q → ℂ) (hv : v ≠ 0)
    (eig : ∀ i, ∑ j, (X i j : ℂ) * v j = z * v i) (T : ℕ)
    (lo : (1:ℝ)/5 ≤ T * ‖1-z‖) (hi : T * ‖1-z‖ ≤ (1:ℝ)/4)
    (a b : ℕ) (hb : b ≤ T) (gap : T ≤ 4 * (b-a)) (pos : 0 < T) :
    ∃ i j, 1/(64*(Fintype.card Q : ℝ)) ≤ |((X^a) i j : ℝ) - ((X^b) i j : ℝ)| := by
  obtain ⟨i,j,h⟩ := entryWitness (fun i j => ((X^a) i j : ℂ)) (fun i j => ((X^b) i j : ℂ))
    _ _ v hv (powers X z v eig a) (powers X z v eig b) (scalarSep z T lo hi a b hb gap pos)
  rw [
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨i,j,(one_div_le_one_div_of_le (by positivity) (by linarith only [hd])).trans h⟩

theorem radial (X : Matrix Q Q ℝ) (z : ℂ) (v : Q → ℂ) (hv : v ≠ 0)
    (eig : ∀ i, ∑ j, (X i j : ℂ) * v j = z * v i) (hz : ‖z‖ < 1) (T : ℕ)
    (lo : (1:ℝ)/5 ≤ T * (1-‖z‖)) (hi : T * (1-‖z‖) ≤ (1:ℝ)/4)
    (a b : ℕ) (hb : b ≤ T) (gap : T ≤ 4 * (b-a)) (pos : 0 < T) :
    ∃ i j, 1/(64*(Fintype.card Q : ℝ)) ≤ |((X^a) i j : ℝ) - ((X^b) i j : ℝ)| := by
  obtain ⟨i,j,h⟩ := entryWitness (fun i j => ((X^a) i j : ℂ)) (fun i j => ((X^b) i j : ℂ))
    _ _ v hv (powers X z v eig a) (powers X z v eig b) (radialSep z hz T lo hi a b hb gap pos)
  rw [
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨i,j,(one_div_le_one_div_of_le (by positivity) (by linarith only [hd])).trans h⟩

end LT.QSpec


namespace LT.QSpec
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

omit [Nonempty Q] in
private theorem realPow (Y : Matrix Q Q ℝ) (z : ℂ) (v : Q → ℂ)
    (eig : ∀ i, ∑ j, (Y i j : ℂ) * v j = z * v i) (n : ℕ) (i : Q) :
    ∑ j, ((Y^n) i j : ℂ) * v j = z^n * v i := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply, apply_ite (fun q : ℝ => (q:ℂ))]
  | succ n ih =>
    have rep (j : Q) : ((Y^(n+1)) i j : ℂ) =
        ∑ k, (Y i k : ℂ) * ((Y^n) k j : ℂ) := by
      rw [pow_succ', Matrix.mul_apply]
      change Complex.ofRealHom (∑ k, Y i k * (Y^n) k j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun _ _ => Complex.ofReal_mul _ _)
    calc
      _ = ∑ j, ∑ k, (Y i k : ℂ) * (((Y^n) k j : ℂ) * v j) := by
        simp only [rep, Finset.sum_mul, mul_assoc]
      _ = ∑ k, (Y i k : ℂ) * (z^n * v k) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ih]
      _ = z^n * (∑ k, (Y i k : ℂ) * v k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = z^(n+1) * v i := by rw [eig, pow_succ, mul_assoc]

def Rows (X : Matrix Q Q ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1)

omit [Nonempty Q] in
theorem rowsPow {X : Matrix Q Q ℝ} (h : Rows X) (n : ℕ) : Rows (X^n) := by
  induction n with
  | zero =>
    constructor
    · intro i j
      rw [pow_zero,Matrix.one_apply]
      split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ']
    constructor
    · intro i j
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (h.1 i k) (ih.1 k j))
    · intro i
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ih.2, mul_one,h.2]

omit [Nonempty Q] in
theorem perturb {X Y : Matrix Q Q ℝ} (hx : Rows X) (hy : Rows Y) (δ : ℝ)
    (h : ∀ i, ∑ j, |X i j - Y i j| ≤ δ) (n : ℕ) (i j : Q) :
    |(X^n) i j - (Y^n) i j| ≤ n * δ := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hY := rowsPow hy n
    rw [pow_succ', pow_succ' Y, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have each (k : Q) : |X i k * (X^n) k j - Y i k * (Y^n) k j| ≤
        X i k * (n * δ) + |X i k - Y i k| := by
      rw [show X i k * (X^n) k j - Y i k * (Y^n) k j =
        X i k * ((X^n) k j - (Y^n) k j) + (X i k-Y i k) * (Y^n) k j by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (hx.1 i k),abs_of_nonneg (hY.1 k j)]
      have le : (Y^n) k j ≤ 1 := by
        rw [← hY.2 k]
        exact Finset.single_le_sum (f := fun l => (Y^n) k l)
          (fun l _ => hY.1 k l) (Finset.mem_univ j)
      exact add_le_add (mul_le_mul_of_nonneg_left (ih k) (hx.1 i k))
        (mul_le_of_le_one_right (abs_nonneg _) le)
    apply (Finset.sum_le_sum (fun k _ => each k)).trans
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hx.2, Nat.cast_succ, add_mul, one_mul, one_mul]
    exact add_le_add le_rfl (h i)

theorem separateNear (X Y : Matrix Q Q ℝ) (hx : Rows X) (hy : Rows Y)
    (z : ℂ) (v : Q → ℂ) (hv : v ≠ 0)
    (eig : ∀ i, ∑ j, (Y i j : ℂ) * v j = z * v i)
    (T : ℕ) (lo : (1:ℝ)/5 ≤ T * ‖1-z‖) (hi : T * ‖1-z‖ ≤ (1:ℝ)/4)
    (δ : ℝ) (nn : 0 ≤ δ) (err : ∀ i, ∑ j, |X i j - Y i j| ≤ δ)
    (budget : T * δ ≤ 1/(128*(Fintype.card Q : ℝ)))
    (a b : ℕ) (hb : b ≤ T) (gap : T ≤ 4 * (b-a)) (pos : 0 < T) :
    ∃ i j, 1/(64*(Fintype.card Q : ℝ)) ≤ |(X^a) i j - (X^b) i j| := by
  obtain ⟨i,j,h⟩ := entryWitness (fun i j => ((Y^a) i j : ℂ)) (fun i j => ((Y^b) i j : ℂ))
    _ _ v hv (realPow Y z v eig a) (realPow Y z v eig b) (scalarSep z T lo hi a b hb gap pos)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have ha : a ≤ T := by omega
  have ea := (perturb hx hy δ err a i j).trans
    ((mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ T by exact_mod_cast ha) nn).trans budget)
  have eb := (perturb hx hy δ err b i j).trans
    ((mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ T by exact_mod_cast hb) nn).trans budget)
  rw [abs_sub_comm] at ea
  have tri := (abs_sub_le ((Y^a) i j) ((X^a) i j) ((Y^b) i j)).trans
    (add_le_add ea ((abs_sub_le ((X^a) i j) ((X^b) i j) ((Y^b) i j)).trans
      (add_le_add le_rfl eb)))
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have den (d : ℝ) (_ : 0 < d) :
      1/(128*d) + (1/(64*d)+1/(128*d)) = 1/(32*d) := by
    simp only [div_mul_eq_div_div]
    ring
  refine ⟨i,j,?_⟩
  linarith only [h,tri,den _ hd]

end LT.QSpec
namespace LT.QSpec
/-- First crossing of an inverse time threshold. No monotonicity is used. -/
theorem crossing (Δ : ℕ → ℝ) (D : ℝ) (N L : ℕ) (hn : 5 ≤ N)
    (pos : ∀ k, 0 < Δ k) (adj : ∀ k, Δ k ≤ D * Δ (k+1))
    (start : (1:ℝ)/(4*N) < Δ 0) (finish : Δ L ≤ (1:ℝ)/(4*N)) :
    ∃ j T : ℕ, j ≤ L ∧ N ≤ T ∧ (T:ℝ) ≤ D*N ∧
      (1:ℝ)/5 ≤ T*Δ j ∧ T*Δ j ≤ (1:ℝ)/4 := by
  classical
  have ex : ∃ k, Δ k ≤ (1:ℝ)/(4*N) := ⟨L,finish⟩
  let j := Nat.find ex
  have small : Δ j ≤ (1:ℝ)/(4*N) := Nat.find_spec ex
  have cap : j ≤ L := Nat.find_min' ex finish
  have jpos : j ≠ 0 := by
    intro hj
    rw [hj] at small
    exact start.not_ge small
  have pr := Nat.find_min ex (show j-1 < j by omega)
  have comp := adj (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at comp
  have last := (lt_of_not_ge pr).trans_le comp
  have five : (5:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < 4 * N := by linarith only [five]
  have lower := (div_lt_iff₀ hp).mp last
  have upper := (le_div_iff₀ hp).mp small
  let T := ⌊((1:ℝ)/4)/(Δ j)⌋₊
  have lo : (1:ℝ)/4 < ((T:ℝ)+1)*Δ j := (div_lt_iff₀ (pos j)).mp (Nat.lt_floor_add_one _)
  have hi : (T:ℝ)*Δ j ≤ (1:ℝ)/4 :=
    (le_div_iff₀ (pos j)).mp (Nat.floor_le (div_nonneg (by norm_num) (pos j).le))
  have le : (N:ℝ) ≤ T := by
    have b : (N:ℝ) ≤ ((1:ℝ)/4)/(Δ j) := (le_div_iff₀ (pos j)).mpr (by linarith only [upper])
    exact_mod_cast (Nat.le_floor b : N ≤ T)
  have high : (T:ℝ) ≤ D*N := by
    apply le_of_mul_le_mul_right _ (pos j)
    linarith only [lower,hi]
  have up := mul_le_mul_of_nonneg_right five (pos j).le
  exact ⟨j,T,cap,by exact_mod_cast le,high,by linarith only [lo,up,upper],hi⟩
end LT.QSpec

namespace LT.QSpec
open Polynomial

/-- A crude coefficient estimate suffices; no need for elementary symmetric
polynomials or an assumption on the arguments of the complex roots. -/
theorem coeffFromRoots (N : ℕ) (P : ℂ[X]) (deg : P.natDegree ≤ N)
    (d : ℝ) (nn : 0 ≤ d) (inside : ∀ z, P.IsRoot z → d ≤ ‖z‖)
    (k : ℕ) : ‖P.coeff k‖ * d^k ≤ 2^N * ‖P.coeff 0‖ := by
  induction N generalizing P k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_zero,mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
    | succ k =>
      by_cases low : P.natDegree = 0
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero,zero_mul]
        positivity
      have posdeg : 0 < P.degree := by
        exact Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero low)
      obtain ⟨z,root⟩ := Complex.exists_root posdeg
      obtain ⟨Q,fac⟩ := dvd_iff_isRoot.mpr root
      have nz : Q ≠ 0 := by
        intro h
        rw [h,mul_zero] at fac
        exact low (by rw [fac]; simp)
      have qdeg : Q.natDegree ≤ n := by
        rw [fac,natDegree_mul (X_sub_C_ne_zero z) nz,natDegree_X_sub_C] at deg
        omega
      have qin (x : ℂ) (h : Q.IsRoot x) : d ≤ ‖x‖ := by
        apply inside
        rw [IsRoot.def, fac, eval_mul, IsRoot.def.mp h,mul_zero]
      have t := ih Q qdeg qin
      rw [fac,sub_mul,coeff_sub,coeff_sub,coeff_X_mul,coeff_X_mul_zero,
          coeff_C_mul,coeff_C_mul,zero_sub,norm_neg,Complex.norm_mul]
      apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg nn _)).trans
      rw [Complex.norm_mul, add_mul]
      have first := mul_le_mul (t k) (inside z root) nn (by positivity)
      have second := mul_le_mul_of_nonneg_right (t (k+1)) (norm_nonneg z)
      rw [pow_succ] at second
      rw [pow_succ, pow_succ]
      linarith only [first,second]

theorem rootFromCoeff (N : ℕ) (P : ℂ[X]) (deg : P.natDegree ≤ N)
    (nz : 0 < ‖P.coeff 0‖) (d R : ℝ) (nn : 0 ≤ d) (le : 1 ≤ R)
    (up : ∀ k, ‖P.coeff k‖ * d^k ≤ R * ‖P.coeff 0‖)
    (z : ℂ) (root : P.IsRoot z) :
    d ≤ ((N:ℝ)+1) * R * ‖z‖ := by
  by_cases big : d ≤ ‖z‖
  · exact big.trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (by simp) le))
  have close : ‖z‖ ≤ d := le_of_not_ge big
  have elim : ∑ k ∈ Finset.range P.natDegree, P.coeff (k+1) * z^(k+1) = -P.coeff 0 := by
    rw [IsRoot.def, eval_eq_sum_range, Finset.sum_range_succ',pow_zero,mul_one] at root
    exact eq_neg_of_add_eq_zero_left root
  have vanish (k : ℕ) : ‖P.coeff (k+1) * z^(k+1)‖ * d ≤
      R * ‖P.coeff 0‖ * ‖z‖ := by
    have bound := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) close k) (norm_nonneg (P.coeff (k+1)))
    rw [Complex.norm_mul,Complex.norm_pow,pow_succ]
    calc
      _ = (‖P.coeff (k+1)‖ * ‖z‖^k) * d * ‖z‖ := by ring
      _ ≤ (‖P.coeff (k+1)‖ * d^k) * d * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound nn) (norm_nonneg _)
      _ ≤ R * ‖P.coeff 0‖ * ‖z‖ := by
        rw [mul_assoc (‖P.coeff (k+1)‖),← pow_succ]
        exact mul_le_mul_of_nonneg_right (up (k+1)) (norm_nonneg _)
  have main := mul_le_mul_of_nonneg_right
    (norm_sum_le (Finset.range P.natDegree) (fun k => P.coeff (k+1)*z^(k+1))) nn
  rw [elim, norm_neg, Finset.sum_mul] at main
  have bound := main.trans (Finset.sum_le_card_nsmul _ _ _ (fun k _ => vanish k))
  rw [Finset.card_range,nsmul_eq_mul] at bound
  have leN : (P.natDegree:ℝ) ≤ (N:ℝ)+1 :=
    (show (P.natDegree:ℝ) ≤ (N:ℝ) by exact_mod_cast deg).trans (by simp)
  have rpos : 0 < R := zero_lt_one.trans_le le
  have last := bound.trans (mul_le_mul_of_nonneg_right leN (by positivity))
  apply le_of_mul_le_mul_left _ nz
  linarith only [last]

theorem compareRoots (N : ℕ) (P Q : ℂ[X]) (dp : P.natDegree ≤ N) (dq : Q.natDegree ≤ N)
    (nz : 0 < ‖Q.coeff 0‖) (E : ℝ) (e : 1 ≤ E)
    (upper : ∀ k, ‖Q.coeff k‖ ≤ E * ‖P.coeff k‖)
    (lower : ‖P.coeff 0‖ ≤ E * ‖Q.coeff 0‖)
    (d : ℝ) (nn : 0 ≤ d) (inside : ∀ z, P.IsRoot z → d ≤ ‖z‖)
    (z : ℂ) (root : Q.IsRoot z) :
    d ≤ ((N:ℝ)+1) * (2^N * E^2) * ‖z‖ := by
  have e0 : 0 < E := zero_lt_one.trans_le e
  refine rootFromCoeff N Q dq nz d (2^N * E^2) nn
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ e)) ?_ z root
  intro k
  have h := coeffFromRoots N P dp d nn inside k
  calc
    _ ≤ E * ‖P.coeff k‖ * d^k := mul_le_mul_of_nonneg_right (upper k) (pow_nonneg nn _)
    _ ≤ E * (2^N * ‖P.coeff 0‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h e0.le
    _ ≤ E * (2^N * (E * ‖Q.coeff 0‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lower (by positivity)) e0.le
    _ = _ := by ring

end LT.QSpec


namespace LT.QSpec
open Polynomial Matrix

noncomputable section
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

def SubRows (M : Matrix Q Q ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j ≤ 1

theorem detBound (M : Matrix Q Q ℝ) (h : SubRows M) : 0 ≤ (1-M).det := by
  let g := fun t : ℝ => (1 - t • M).det
  have cont : Continuous g := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact continuous_const.sub (continuous_id.mul continuous_const)
  by_contra! hn
  have small : g 1 < 0 := by simpa [g] using hn
  have large : 0 ≤ g 0 := by simp [g]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨small.le,large⟩)
  have lt : t < 1 := ht.2.lt_of_ne (fun e => by rw [e] at eq; exact small.ne eq)
  obtain ⟨v,vne,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr eq
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,sub_eq_zero] at k
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  have bound (j : Q) := hr j (Finset.mem_univ j)
  have pos : 0 < |v r| := by
    by_contra! no
    apply vne
    funext j
    exact abs_eq_zero.mp (le_antisymm ((bound j).trans no) (abs_nonneg _))
  have e : |v r| ≤ t * |v r| := by
    have u := congrFun k r
    change v r = t * ∑ j, M r j * v j at u
    conv => lhs; rw [u,abs_mul,abs_of_nonneg ht.1]
    apply mul_le_mul_of_nonneg_left _ ht.1
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (g := fun j => M r j * |v r|) (fun j _ => ?_)).trans
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left pos.le (h.2 r)
    · rw [abs_mul,abs_of_nonneg (h.1 r j)]
      exact mul_le_mul_of_nonneg_left (bound j) (h.1 r j)
  exact (mul_lt_of_lt_one_left pos lt).not_ge e

def tilt (s : Finset Q) (M : Matrix Q Q ℝ) : Matrix Q Q ℝ[X] :=
  Matrix.of (fun i j => C ((1-M) i j) +
    if i ∈ s then X * C ((1 : Matrix Q Q ℝ) i j) else 0)

omit [Nonempty Q] [Fintype Q] in
theorem tilt_row (s : Finset Q) (M : Matrix Q Q ℝ) (i : Q) (fresh : i ∉ s)
    (j : Q) :
    tilt (insert i s) M i j = tilt s M i j + X * tilt s (M.updateRow i 0) i j := by
  simp [tilt, fresh]

omit [Nonempty Q] in
theorem tilt_insert (s : Finset Q) (M : Matrix Q Q ℝ) (i : Q) (fresh : i ∉ s) :
    (tilt (insert i s) M).det =
      (tilt s M).det + X * (tilt s (M.updateRow i 0)).det := by
  let A := tilt s M
  let B := tilt s (M.updateRow i 0)
  have h : tilt (insert i s) M = A.updateRow i (A i + (X : ℝ[X]) • B i) := by
    ext u v : 1
    by_cases e : u = i
    · subst u
      rw [Matrix.updateRow_self]
      exact tilt_row s M i fresh v
    · simp [A,tilt,e]
  have g : A.updateRow i (B i) = B := by
    ext u v : 1
    by_cases e : u = i
    · subst u
      rw [Matrix.updateRow_self]
    · simp [A,B,tilt,e]
  rw [h,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,Matrix.det_updateRow_smul,g]

theorem tilt_nn (s : Finset Q) (M : Matrix Q Q ℝ) (h : SubRows M)
    (k : ℕ) : 0 ≤ ((tilt s M).det).coeff k := by
  induction s using Finset.induction_on generalizing M k with
  | empty =>
    have e : tilt ∅ M = Polynomial.C.mapMatrix (1-M) := by
      ext i j : 1
      simp [tilt]
    rw [e,← RingHom.map_det, coeff_C]
    split
    · exact detBound M h
    · exact le_rfl
  | insert i s notin ih =>
    have sub : SubRows (M.updateRow i 0) := by
      constructor
      · intro a b
        by_cases eq : a = i
        · simp [eq]
        · rw [Matrix.updateRow_ne eq]; exact h.1 a b
      · intro a
        by_cases eq : a = i
        · simp [eq]
        · simp only [Matrix.updateRow_ne eq]
          exact h.2 a
    rw [tilt_insert s M i notin,coeff_add]
    apply add_nonneg (ih M h k)
    cases k with
    | zero => rw [coeff_X_mul_zero]
    | succ k => rw [coeff_X_mul]; exact ih _ sub k

def shifted (M : Matrix Q Q ℝ) : ℝ[X] := (M-1).charpoly

omit [Nonempty Q] in
theorem shifted_eq (M : Matrix Q Q ℝ) : shifted M = (tilt Finset.univ M).det := by
  change (M-1).charmatrix.det = _
  apply congrArg Matrix.det
  ext i j : 1
  simp only [Matrix.charmatrix_apply,tilt,Matrix.of_apply,Finset.mem_univ,
    ite_true,Matrix.sub_apply,map_sub]
  by_cases e : i = j
  · subst i
    simp
    ring
  · simp [e]

theorem shifted_nn (M : Matrix Q Q ℝ) (h : SubRows M) (k : ℕ) :
    0 ≤ (shifted M).coeff k := by
  rw [shifted_eq]
  exact tilt_nn _ _ h _


/- The affine row decomposition $(E-1)w=E x-y$ preserves row sums.
All determinants are polynomials in the same indeterminate. -/
omit [Nonempty Q] in
private theorem affine (M : Matrix Q Q ℝ) (i : Q) (v w : Q → ℝ) (E : ℝ)
    (rel : ∀ j, (E-1)*w j = E*M i j - v j) :
    C E * shifted M = shifted (M.updateRow i v) +
      C (E-1) * shifted (M.updateRow i w) := by
  let A := tilt Finset.univ M
  let B := tilt Finset.univ (M.updateRow i v)
  let D := tilt Finset.univ (M.updateRow i w)
  have rows : C E • A i = B i + C (E-1) • D i := by
    funext j
    have rt := congrArg (fun x : ℝ => C x) (rel j)
    simp only [map_mul,map_sub,map_one] at rt
    simp only [A,B,D,tilt,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,Matrix.sub_apply,
      Finset.mem_univ,ite_true,Pi.add_apply,Matrix.updateRow_self,map_sub,map_one]
    linear_combination rt
  have row (u : Q → ℝ) : A.updateRow i ((tilt Finset.univ (M.updateRow i u)) i) =
      tilt Finset.univ (M.updateRow i u) := by
    ext a b : 1
    by_cases eq : a = i
    · rw [eq,Matrix.updateRow_self]
    · simp [A,tilt,Matrix.updateRow_ne eq]
  have first := Matrix.det_updateRow_smul A i (C E) (A i)
  rw [rows,Matrix.updateRow_eq_self,Matrix.det_updateRow_add,Matrix.det_updateRow_smul] at first
  rw [shifted_eq,shifted_eq,shifted_eq]
  unfold B D at first
  rw [row,row] at first
  exact first.symm

theorem coeff_update (M : Matrix Q Q ℝ) (h : SubRows M) (i : Q) (v : Q → ℝ)
    (sum : ∑ j, v j = 1) (E : ℝ) (ep : 1 < E) (le : ∀ j, v j ≤ E*M i j)
    (k : ℕ) : (shifted (M.updateRow i v)).coeff k ≤ E * (shifted M).coeff k := by
  let w := fun j => (E*M i j - v j)/(E-1)
  have pos : 0 < E-1 := sub_pos.mpr ep
  have wsum : ∑ j, w j ≤ 1 := by
    simp only [w, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sum]
    apply (div_le_iff₀ pos).mpr
    have e := mul_le_mul_of_nonneg_left (h.2 i) (zero_le_one.trans ep.le)
    linarith only [e]
  have sub : SubRows (M.updateRow i w) := by
    constructor
    · intro a b
      by_cases eq : a = i
      · rw [eq,Matrix.updateRow_self]
        exact div_nonneg (sub_nonneg.mpr (le b)) pos.le
      · rw [Matrix.updateRow_ne eq]; exact h.1 a b
    · intro a
      by_cases eq : a = i
      · rw [eq,Matrix.updateRow_self]; exact wsum
      · rw [Matrix.updateRow_ne eq]; exact h.2 a
  have rel (j : Q) : (E-1)*w j = E*M i j - v j := mul_div_cancel₀ _ pos.ne'
  have cmp := congrArg (fun P : ℝ[X] => P.coeff k) (affine M i v w E rel)
  simp only [coeff_C_mul,coeff_add] at cmp
  rw [cmp]
  exact le_add_of_nonneg_right (mul_nonneg pos.le (shifted_nn _ sub _))

theorem coeff_compare (M N : Matrix Q Q ℝ) (hm : SubRows M)
    (nn : ∀ i j, 0 ≤ N i j) (sum : ∀ i, ∑ j, N i j = 1)
    (E : ℝ) (ep : 1 < E) (le : ∀ i j, N i j ≤ E*M i j)
    (k : ℕ) : (shifted N).coeff k ≤ E^(Fintype.card Q) * (shifted M).coeff k := by
  let mix (s : Finset Q) : Matrix Q Q ℝ := Matrix.of (fun i => if i ∈ s then N i else M i)
  have sub (s : Finset Q) : SubRows (mix s) := by
    constructor
    · intro i j
      by_cases mem : i ∈ s
      · simpa only [mix,Matrix.of_apply,mem,ite_true] using nn i j
      · simpa only [mix,Matrix.of_apply,mem,ite_false] using hm.1 i j
    · intro i
      by_cases mem : i ∈ s
      · simpa only [mix,Matrix.of_apply,mem,ite_true] using (sum i).le
      · simpa only [mix,Matrix.of_apply,mem,ite_false] using hm.2 i
  have aux (s : Finset Q) : (shifted (mix s)).coeff k ≤ E^s.card * (shifted M).coeff k := by
    induction s using Finset.induction_on with
    | empty =>
      have e : mix ∅ = M := by ext i j : 1; simp [mix]
      simp [e]
    | insert i s fresh ih =>
      have eq : mix (insert i s) = (mix s).updateRow i (N i) := by
        ext a b : 1
        by_cases e : a = i
        · simp [e,mix]
        · simp [mix,e]
      have up (j : Q) : N i j ≤ E * mix s i j := by simpa [mix,fresh] using le i j
      rw [eq,Finset.card_insert_of_notMem fresh,pow_succ',mul_assoc]
      exact (coeff_update (mix s) (sub s) i (N i) (sum i) E ep up k).trans
        (mul_le_mul_of_nonneg_left ih (zero_le_one.trans ep.le))
  have e : mix Finset.univ = N := by ext i j : 1; simp [mix]
  simpa only [e, Finset.card_univ] using aux Finset.univ

end
end LT.QSpec

namespace LT.QSpec
open Polynomial Matrix
noncomputable section
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

def ratio (N : ℕ) (E : ℝ) := ((N:ℝ)+1)*(2^N*(E^N)^2)

def shiftedC (M : Matrix Q Q ℝ) : ℂ[X] := (shifted M).map Complex.ofRealHom

omit [Nonempty Q] in
private theorem shiftEigen (M : Matrix Q Q ℝ) (z : ℂ) (root : (shiftedC M).IsRoot z) :
    ∃ v : Q → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, (M i j : ℂ) * v j = (1+z)*v i := by
  rw [shiftedC,shifted,← Matrix.charpoly_map,IsRoot.def,Matrix.eval_charpoly] at root
  obtain ⟨v,ne,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr root
  have mat : (M-1).map (⇑Complex.ofRealHom) = M.map (⇑Complex.ofRealHom) - 1 := by
    ext i j : 1
    simp only [Matrix.sub_apply,Matrix.map_apply,map_sub,Matrix.one_apply]
    split <;> simp
  rw [mat, Matrix.sub_mulVec,sub_eq_zero,Matrix.sub_mulVec,Matrix.one_mulVec, Matrix.scalar_apply] at eq
  refine ⟨v,ne,fun i => ?_⟩
  have e := congrFun eq i
  rw [Matrix.mulVec_diagonal,Pi.sub_apply] at e
  change ((M.map (⇑Complex.ofRealHom)) *ᵥ v) i = _
  rw [add_mul,one_mul]
  linear_combination -e

theorem shifted_norm (M : Matrix Q Q ℝ) (h : Rows M) (k : ℕ) :
    ‖(shiftedC M).coeff k‖ = (shifted M).coeff k := by
  rw [shiftedC,coeff_map]
  change ‖((shifted M).coeff k : ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shifted_nn M ⟨h.1,fun i => (h.2 i).le⟩ k)]

private theorem leastRoot (P : ℂ[X]) (h : 0 < P.natDegree) (pc : 0 < ‖P.coeff 0‖) :
    ∃ z : ℂ, P.IsRoot z ∧ 0 < ‖z‖ ∧ ∀ y, P.IsRoot y → ‖z‖ ≤ ‖y‖ := by
  have nz : P ≠ 0 := by intro e; simp [e] at h
  obtain ⟨y,hy⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp h)
  have nr : P.roots ≠ 0 := by
    intro e
    have ymem := (mem_roots nz).mpr hy
    simp [e] at ymem
  obtain ⟨z,hz,least⟩ := Multiset.exists_min_image (fun a : ℂ => ‖a‖) nr
  have rt := (mem_roots nz).mp hz
  refine ⟨z,rt,?_,fun y h' => least y ((mem_roots nz).mpr h')⟩
  apply norm_pos_iff.mpr
  intro zero
  rw [zero,IsRoot.def,← coeff_zero_eq_eval_zero] at rt
  simp [rt] at pc

theorem chain (M : ℕ → Matrix Q Q ℝ) (h : ∀ j, Rows (M j))
    (m : ℕ) (hm : m < Fintype.card Q)
    (vanish : ∀ k < m, (shifted (M 0)).coeff k = 0)
    (positive : 0 < (shifted (M 0)).coeff m)
    (E : ℝ) (ep : 1 < E)
    (upper : ∀ j a b, M (j+1) a b ≤ E * M j a b)
    (lower : ∀ j a b, M j a b ≤ E * M (j+1) a b) :
    ∃ Δ : ℕ → ℝ, (∀ j, 0 < Δ j) ∧
      (∀ j, Δ j ≤ ratio (Fintype.card Q) E * Δ (j+1)) ∧
      (∀ j, (Δ j)^(Fintype.card Q - m) ≤
        2^(Fintype.card Q) * (shifted (M j)).coeff m) ∧
      ∀ j, ∃ (z : ℂ) (v : Q → ℂ), ‖1-z‖ = Δ j ∧ v ≠ 0 ∧
        ∀ i, ∑ k, (M j i k : ℂ) * v k = z * v i := by
  let n := Fintype.card Q
  have sub (j : ℕ) : SubRows (M j) := ⟨(h j).1,fun i => ((h j).2 i).le⟩
  have up (j : ℕ) := coeff_compare _ _ (sub j) (h (j+1)).1 (h (j+1)).2 E ep (upper j)
  have lo (j : ℕ) := coeff_compare _ _ (sub (j+1)) (h j).1 (h j).2 E ep (lower j)
  have nz (j : ℕ) : 0 < (shifted (M j)).coeff m := by
    induction j with
    | zero => exact positive
    | succ j ih =>
      have prod := ih.trans_le (lo j m)
      exact pos_of_mul_pos_right prod (pow_nonneg (zero_le_one.trans ep.le) _)
  have van (j : ℕ) (k : ℕ) (hk : k < m) : (shifted (M j)).coeff k = 0 := by
    induction j with
    | zero => exact vanish k hk
    | succ j ih =>
      have e := up j k
      rw [ih,mul_zero] at e
      exact le_antisymm e (shifted_nn _ (sub _) _)
  have div (j : ℕ) : X^m ∣ shiftedC (M j) := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [shiftedC,coeff_map,van j k hk,map_zero]
  choose P fac using div
  have co (j k : ℕ) : ‖(P j).coeff k‖ = (shifted (M j)).coeff (k+m) := by
    rw [← shifted_norm _ (h j),fac j,coeff_X_pow_mul]
  have cp (j : ℕ) : 0 < ‖(P j).coeff 0‖ := by rw [co,Nat.zero_add]; exact nz _
  have dg (j : ℕ) : (P j).natDegree = n-m := by
    have notz : P j ≠ 0 := by intro e; have u := cp j; simp [e] at u
    have e : (shiftedC (M j)).natDegree = n := by
      rw [shiftedC,shifted,natDegree_map,Matrix.charpoly_natDegree_eq_dim]
    rw [fac j, natDegree_mul (pow_ne_zero _ X_ne_zero) notz, natDegree_X_pow] at e
    omega
  have deg (j : ℕ) : (P j).natDegree ≤ n := by rw [dg]; exact Nat.sub_le _ _
  have hp (j : ℕ) : 0 < (P j).natDegree := by rw [dg]; exact Nat.sub_pos_of_lt hm
  choose z root pos least using fun j => leastRoot (P j) (hp j) (cp j)
  refine ⟨fun j => ‖z j‖,pos,?_,?_,?_⟩
  · intro j
    apply compareRoots n _ _ (deg j) (deg (j+1)) (cp _) (E^n) (one_le_pow₀ ep.le)
      ?_ ?_ _ (norm_nonneg _) (least j) _ (root (j+1))
    · intro k
      rw [co,co]
      exact up j _
    · rw [co,co]
      exact lo j _
  · intro j
    have b := coeffFromRoots n _ (deg j) _ (norm_nonneg _) (least j) (n-m)
    have lead : (shifted (M j)).coeff n = 1 := by
      unfold shifted n
      rw [← Matrix.charpoly_natDegree_eq_dim (M j - 1)]
      exact (M j - 1).charpoly_monic.coeff_natDegree
    rw [co,co,Nat.zero_add,Nat.sub_add_cancel hm.le,lead,one_mul] at b
    exact b
  · intro j
    have rt : (shiftedC (M j)).IsRoot (z j) := by
      rw [IsRoot.def,fac j,eval_mul,IsRoot.def.mp (root j),mul_zero]
    obtain ⟨v,hv,eig⟩ := shiftEigen _ _ rt
    exact ⟨1+z j,v,by rw [show 1-(1+z j) = -z j by ring,norm_neg],hv,eig⟩

end
end LT.QSpec

namespace LT.QSpec
open Polynomial Matrix
noncomputable section
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

/-- A quantitative sufficient condition stated entirely in terms of real
matrices and one coefficient of their shifted characteristic polynomial.
The constants D and d0 are chosen before N and before the cutoff L.
The actual block may vary with both j and N. -/
theorem fromSeries (M : ℕ → Matrix Q Q ℝ) (h : ∀ j, Rows (M j))
    (m : ℕ) (hm : m < Fintype.card Q)
    (vanish : ∀ k < m, (shifted (M 0)).coeff k = 0)
    (positive : 0 < (shifted (M 0)).coeff m)
    (E : ℝ) (ep : 1 < E)
    (upper : ∀ j a b, M (j+1) a b ≤ E * M j a b)
    (lower : ∀ j a b, M j a b ≤ E * M (j+1) a b) :
    ∃ D d₀ : ℝ, 0 < D ∧ 0 < d₀ ∧ ∀ N L : ℕ, 5 ≤ N → 1/(4*(N:ℝ)) < d₀ →
      2^(Fintype.card Q) * (shifted (M L)).coeff m ≤
        (1/(4*(N:ℝ)))^(Fintype.card Q - m) →
      ∃ j T : ℕ, j ≤ L ∧ N ≤ T ∧ (T:ℝ) ≤ D*N ∧
        ∀ A : Matrix Q Q ℝ, Rows A → ∀ δ : ℝ, 0 ≤ δ →
          (∀ i, ∑ k, |A i k - M j i k| ≤ δ) →
          D*N*δ ≤ 1/(128*(Fintype.card Q : ℝ)) →
          ∀ a b : ℕ, b ≤ T → T ≤ 4 * (b-a) →
          ∃ i k, 1/(64*(Fintype.card Q : ℝ)) ≤ |(A^a) i k - (A^b) i k| := by
  obtain ⟨Δ,pos,adj,upperRoot,root⟩ := chain M h m hm vanish positive E ep upper lower
  let D := ratio (Fintype.card Q) E
  have ep' := zero_lt_one.trans ep
  have dpos : 0 < D := by unfold D ratio; positivity
  refine ⟨D, Δ 0,dpos,pos 0,?_⟩
  intro N L hn large small
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have endBound : Δ L ≤ 1/(4*N) := by
    by_contra! fail
    have bad := pow_lt_pow_left₀ fail (by positivity) (by omega : Fintype.card Q - m ≠ 0)
    exact bad.not_ge ((upperRoot L).trans small)
  obtain ⟨j,T,jl,tn,largeT,lo,hi⟩ := crossing Δ D N L hn pos adj large endBound
  obtain ⟨z,v,dz,hv,eig⟩ := root j
  rw [← dz] at lo hi
  refine ⟨j,T,jl,tn,largeT,?_⟩
  intro A ha δ nn err smallErr a b hb gap
  have budget := (mul_le_mul_of_nonneg_right largeT nn).trans smallErr
  exact separateNear A (M j) ha (h j) z v hv eig T lo hi δ nn err budget a b hb gap (by omega)

end
end LT.QSpec


namespace LT.QSpec
open Polynomial Matrix
noncomputable section
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

omit [Nonempty Q] in
private theorem updated (M : Matrix Q Q ℝ) (h : Rows M) (i : Q) (v : Q → ℝ)
    (nn : ∀ j, 0 ≤ v j) (sum : ∑ j, v j = 1) : Rows (M.updateRow i v) := by
  constructor
  · intro a b
    by_cases e : a = i
    · rw [e, Matrix.updateRow_self]; exact nn b
    · rw [Matrix.updateRow_ne e]; exact h.1 a b
  · intro a
    by_cases e : a = i
    · rw [e,Matrix.updateRow_self]; exact sum
    · rw [Matrix.updateRow_ne e]; exact h.2 a

omit [Nonempty Q] in
private theorem balance (M : Matrix Q Q ℝ) (i : Q) (v u w : Q → ℝ) (τ : ℝ) (hp : 0 < τ)
    (rel : ∀ j, M i j + τ * u j = v j + τ * w j) (m : ℕ) :
    (shifted M).coeff m + τ * (shifted (M.updateRow i u)).coeff m =
    (shifted (M.updateRow i v)).coeff m + τ * (shifted (M.updateRow i w)).coeff m := by
  let B := M.updateRow i (fun j => (M i j + τ * u j)/(1+τ))
  have res (v' : Q → ℝ) : B.updateRow i v' = M.updateRow i v' := by
    ext a b : 1
    by_cases e : a = i <;> simp [B,Matrix.updateRow_apply,e]
  have avg (j : Q) : (1+τ)*B i j = M i j + τ * u j := by
    unfold B
    rw [Matrix.updateRow_self,mul_div_cancel₀ _ (by positivity : 1+τ ≠ 0)]
  have h₁ := affine B i (M i) u (1+τ) (by intro j; rw [avg]; ring)
  have h₂ := affine B i v w (1+τ) (by intro j; rw [avg,rel]; ring)
  have e := h₁.symm.trans h₂
  rw [res, Matrix.updateRow_eq_self, res, res, res,add_sub_cancel_left] at e
  simpa only [coeff_add,coeff_C_mul] using congrArg (fun p : ℝ[X] => p.coeff m) e

/-- A uniform upper bound for a fixed shifted characteristic coefficient,
obtained by comparison with the matrix having all rows uniform. -/
theorem cap (m : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ M : Matrix Q Q ℝ, Rows M →
    (shifted M).coeff m ≤ B := by
  let n : ℝ := Fintype.card Q
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let F : Matrix Q Q ℝ := Matrix.of (fun _ _ => 1/n)
  have hf : SubRows F := by
    constructor
    · intro i j; exact (one_div_pos.mpr pos).le
    · intro i
      simp only [F, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_of_eq (mul_one_div_cancel pos.ne')
  refine ⟨1+(1+n)^(Fintype.card Q)*(shifted F).coeff m,?_,?_⟩
  · have a := shifted_nn F hf m
    positivity
  intro M hm
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply coeff_compare F M hf hm.1 hm.2 (1+n) (by linarith) _ m
  intro i j
  have h : M i j ≤ 1 := by
    rw [← hm.2 i]
    exact Finset.single_le_sum (f := fun k => M i k) (fun k _ => hm.1 i k) (Finset.mem_univ j)
  apply h.trans
  change 1 ≤ (1+n) * (1/n)
  rw [add_mul,mul_one_div_cancel pos.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem shiftedLip (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M U : Matrix Q Q ℝ, Rows M → Rows U →
      ∀ δ : ℝ, 0 < δ → (∀ i j, |M i j - U i j| ≤ δ) →
      (shifted M).coeff m ≤ (shifted U).coeff m + C*δ := by
  obtain ⟨B,bp,bound⟩ := cap (Q := Q) m
  let n : ℝ := Fintype.card Q
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨n*n*B,by positivity,?_⟩
  intro M U hm hu δ dp err
  let τ := n * δ
  have tp : 0 < τ := mul_pos pos dp
  let u : Q → ℝ := fun _ => 1/n
  have sum : ∑ j, u j = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel pos.ne'
  let w (i j : Q) := u j + (M i j - U i j)/τ
  have bal (i j : Q) : M i j + τ * u j = U i j + τ * w i j := by
    unfold w
    rw [mul_add, mul_div_cancel₀ _ tp.ne']
    ring
  have wn (i j : Q) : 0 ≤ w i j := by
    apply nonneg_of_mul_nonneg_right _ tp
    have eq : τ * u j = δ := by
      change n * δ * (1/n) = _
      rw [mul_comm n δ,mul_assoc,mul_one_div_cancel pos.ne',mul_one]
    linarith only [bal i j,eq,(abs_le.mp (err i j)).1]
  have ws (i : Q) : ∑ j, w i j = 1 := by
    simp only [w,Finset.sum_add_distrib,sum,← Finset.sum_div,Finset.sum_sub_distrib,
      hm.2,hu.2,sub_self,zero_div,add_zero]
  let mix (s : Finset Q) : Matrix Q Q ℝ := Matrix.of (fun i => if i ∈ s then U i else M i)
  have sub (s : Finset Q) : Rows (mix s) := by
    constructor
    · intro i j
      by_cases mem : i ∈ s
      · simpa only [mix,Matrix.of_apply,mem,ite_true] using hu.1 i j
      · simpa only [mix,Matrix.of_apply,mem,ite_false] using hm.1 i j
    · intro i
      by_cases mem : i ∈ s
      · simpa only [mix,Matrix.of_apply,mem,ite_true] using hu.2 i
      · simpa only [mix,Matrix.of_apply,mem,ite_false] using hm.2 i
  have aux (s : Finset Q) :
      (shifted M).coeff m ≤ (shifted (mix s)).coeff m + s.card * τ * B := by
    induction s using Finset.induction_on with
    | empty =>
      have e : mix ∅ = M := by ext i j : 1; simp [mix]
      simp [e]
    | insert i s fresh ih =>
      have eq : mix (insert i s) = (mix s).updateRow i (U i) := by
        ext a b : 1
        by_cases e : a = i
        · simp [e,mix]
        · simp [mix,e]
      have r (j : Q) : mix s i j + τ * u j = U i j + τ * w i j := by
        simpa only [mix,Matrix.of_apply,fresh,ite_false] using bal i j
      have e := balance (mix s) i (U i) u (w i) τ tp r m
      have hu' := updated _ (sub s) i u (fun _ => (one_div_pos.mpr pos).le) sum
      have lo := mul_nonneg tp.le (shifted_nn _ ⟨hu'.1,fun j => (hu'.2 j).le⟩ m)
      have hi := mul_le_mul_of_nonneg_left
        (bound _ (updated _ (sub s) i (w i) (wn i) (ws i))) tp.le
      rw [eq,Finset.card_insert_of_notMem fresh, Nat.cast_succ]
      linarith only [ih, e, lo, hi]
  have e : mix Finset.univ = U := by ext i j : 1; simp [mix]
  have final := aux Finset.univ
  rw [e,Finset.card_univ] at final
  change _ ≤ _ + n * (n*δ) * B at final
  linarith only [final]

end
end LT.QSpec

namespace LT.QSpec
noncomputable section
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

theorem geometricTime (A ρ : ℝ) (ap : 0 < A) (rp : 0 < ρ) (lt : ρ < 1) (k : ℕ) :
    ∃ c : ℕ, ∀ N : ℕ, 0 < N →
      A * ρ^(c * (Nat.log 2 N + 1)) ≤ (1/(4*(N:ℝ)))^k := by
  obtain ⟨u,hu⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < ((1:ℝ)/2)^k by positivity) lt
  obtain ⟨v,hv⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < ((1:ℝ)/4)^k/A by positivity) lt
  refine ⟨v+u,?_⟩
  intro N hn
  let b := Nat.log 2 N + 1
  have bp : 1 ≤ b := by unfold b; omega
  have np : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have lg : (N:ℝ) < 2^b := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  have vl : A * ρ^v ≤ ((1:ℝ)/4)^k := by
    rw [mul_comm]
    exact ((lt_div_iff₀ ap).mp hv).le
  have uL := pow_le_pow_left₀ (by positivity) hu.le b
  rw [← pow_mul ((1:ℝ)/2) k b, Nat.mul_comm k b, pow_mul ((1:ℝ)/2), div_pow, one_pow] at uL
  have scale : ((1:ℝ)/2^b)^k ≤ (1/(N:ℝ))^k :=
    pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le np lg.le) k
  have le : v + u*b ≤ (v+u)*b := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right v bp) _
  calc
    _ ≤ A * ρ^(v + u*b) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le lt.le le) ap.le
    _ ≤ ((1:ℝ)/4)^k * (1/(N:ℝ))^k := by
      rw [pow_add, pow_mul ρ, ← mul_assoc]
      exact mul_le_mul vl (uL.trans scale) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow,div_mul_div_comm,one_mul]

theorem logScale (M : ℕ → Matrix Q Q ℝ) (U : Matrix Q Q ℝ)
    (h : ∀ j, Rows (M j)) (hu : Rows U)
    (m : ℕ) (hm : m < Fintype.card Q)
    (vanish : ∀ k < m, (shifted (M 0)).coeff k = 0)
    (positive : 0 < (shifted (M 0)).coeff m) (drop : (shifted U).coeff m = 0)
    (E : ℝ) (ep : 1 < E)
    (upper : ∀ j a b, M (j+1) a b ≤ E * M j a b)
    (lower : ∀ j a b, M j a b ≤ E * M (j+1) a b)
    (exp : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ j i k, |M j i k - U i k| ≤ C * ρ^j) :
    ∃ (K N₀ : ℕ), ∀ N ≥ N₀, ∃ (j T : ℕ) (z : ℂ) (v : Q → ℂ),
      j+1 ≤ K*(Nat.log 2 N + 1) ∧ N ≤ T ∧ T ≤ K*N ∧ v ≠ 0 ∧
      (∀ i, ∑ r, (M j i r : ℂ)*v r=z*v i) ∧ 1/5 ≤ T*‖1-z‖ ∧ T*‖1-z‖ ≤ 1/4 := by
  obtain ⟨Δ,pos,adj,upperRoot,root⟩ := chain M h m hm vanish positive E ep upper lower
  obtain ⟨C,ρ,cp,rp,lt,err⟩ := exp
  obtain ⟨B,bp,lip⟩ := shiftedLip (Q := Q) m
  let n := Fintype.card Q
  let D := ratio n E
  obtain ⟨c,hc⟩ := geometricTime ((2:ℝ)^n * (B*C)) ρ (by positivity) rp lt (n-m)
  let K := ⌈D⌉₊ + c + 1
  let N₀ := 5 + ⌈1 / (Δ 0)⌉₊
  refine ⟨K,N₀,?_⟩
  intro N hn
  have np : 5 ≤ N := by unfold N₀ at hn; omega
  have nb : ⌈1/(Δ 0)⌉₊ < N := by unfold N₀ at hn; omega
  have ng : 1/(Δ 0) < (N:ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr nb)
  have ng' := (div_lt_iff₀ (pos 0)).mp ng
  have pn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have large : (1:ℝ)/(4*N) < Δ 0 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [ng']
  let L := c * (Nat.log 2 N + 1)
  have finish : Δ L ≤ 1/(4*N) := by
    have e := lip _ _ (h L) hu (C*ρ^L) (by positivity) (err L)
    rw [drop,zero_add] at e
    have t := (upperRoot L).trans (mul_le_mul_of_nonneg_left e (by positivity))
    have k : Δ L ^ (n-m) ≤ (1/(4*(N:ℝ)))^(n-m) := by
      apply le_trans _ (hc N (by omega))
      change _ ≤ (2:ℝ)^n * (B*C) * ρ^L
      rw [mul_assoc (_^n),mul_assoc B]
      exact t
    by_contra! fail
    have diff : m < n := hm
    exact (pow_lt_pow_left₀ fail (by positivity) (by omega : n-m ≠ 0)).not_ge k
  obtain ⟨j,T,jl,tn,high,lo,hi⟩ := crossing Δ D N L np pos adj large finish
  obtain ⟨z,v,dz,hv,eig⟩ := root j
  rw [← dz] at lo hi
  have le : D ≤ (K:ℝ) :=
    (Nat.le_ceil D).trans (Nat.cast_le.mpr (by unfold K; omega))
  have high' : (T:ℝ) ≤ (K:ℝ)*N := high.trans (mul_le_mul_of_nonneg_right le pn.le)
  refine ⟨j,T,z,v,?_,tn,by exact_mod_cast high',hv,eig,lo,hi⟩
  unfold L at jl
  have ge : c+1 ≤ K := by unfold K; omega
  apply le_trans _ (Nat.mul_le_mul_right (Nat.log 2 N + 1) ge)
  rw [Nat.add_mul,one_mul]
  omega

end
end LT.QSpec

namespace LT.Quant
open LT.Probe
noncomputable section

/-- Probability of a truth-valued event under finite tape weights. -/
def bit (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem bit_ge (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

theorem fixedTape {I Ω : Type} [Fintype I] [Fintype Ω]
    (μ : Ω → ℝ) (nn : ∀ o, 0 ≤ μ o) (total : ∑ o, μ o = 1)
    (good : Ω → I → Prop) (β : ℝ)
    (err : ∀ i, ∑ o, μ o * bit (¬good o i) ≤ β)
    (budget : (Fintype.card I : ℝ) * β < 1) :
    ∃ o, ∀ i, good o i := by
  classical
  by_contra bad
  have cover (o : Ω) : 1 ≤ ∑ i, bit (¬good o i) := by
    obtain ⟨i,hi⟩ := not_forall.mp (fun all => bad ⟨o,all⟩)
    calc
      (1:ℝ) = bit (¬good o i) := by simp [bit,hi]
      _ ≤ _ := Finset.single_le_sum (f := fun j => bit (¬good o j))
        (fun j _ => bit_ge _) (Finset.mem_univ i)
  apply budget.not_ge
  calc
    (1:ℝ) = ∑ o, μ o := total.symm
    _ ≤ ∑ o, ∑ i, μ o * bit (¬good o i) := by
      refine Finset.sum_le_sum (fun o _ => ?_)
      rw [← Finset.mul_sum]
      exact le_mul_of_one_le_right (nn o) (cover o)
    _ = ∑ i, ∑ o, μ o * bit (¬good o i) := Finset.sum_comm
    _ ≤ ∑ _i : I, β := Finset.sum_le_sum (fun i _ => err i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {A Q S Ω : Type} [Fintype Q] [Fintype Ω]
/-- A tester only needs to answer the first charge at time H+1.
All transitions and the decoder may be chosen separately for each H. -/
structure Tester (A Q S Ω : Type) [Fintype Ω] where
  μ : Ω → ℝ
  nn : ∀ o, 0 ≤ μ o
  total : ∑ o, μ o = 1
  run : Ω → List (Option A) → S
  stable : ∀ o, Stable (run o)
  read : Ω → S → Q → Q → ℝ

def Acc (p : List A → Q → Q → ℝ) (ε : ℝ) (M : Tester A Q S Ω)
    (o : Ω) (x : List (Option A)) (i j : Q) :=
  |(p (erase x) i j : ℝ) / Fintype.card Q - M.read o (M.run o x) i j| ≤ ε

def Reliable (p : List A → Q → Q → ℝ) (ε β : ℝ) (H : ℕ) (M : Tester A Q S Ω) : Prop :=
  ∀ x, x.length = H → ∀ i j,
    ∑ o, M.μ o * bit (¬Acc p ε M o x i j) ≤ β

def encode (w : List A) (x : List Bool) : List (Option A) :=
  x.flatMap fun b => if b then w.map some else List.replicate w.length none

theorem encLen (w : List A) (x : List Bool) :
    (encode w x).length = x.length * w.length := by
  induction x with
  | nil => simp [encode]
  | cons b x ih =>
    cases b <;> simp only [encode,List.flatMap_cons,List.length_append] at ih ⊢ <;>
      simp [ih, Nat.succ_mul, Nat.add_comm]

theorem encEq (w : List A) (x : List Bool) :
    erase (encode w x) = LT.Inv.blocks w (x.filter id).length := by
  induction x with
  | nil => simp [encode, erase, LT.Inv.blocks]
  | cons b x ih =>
    rw [show encode w (b::x) = (if b then w.map some else List.replicate w.length none) ++ encode w x from rfl,
      eraseAppend,ih]
    cases b <;> simp [erasePad,eraseMap,LT.Inv.blocks]

def test (w : List A) (H : ℕ) (x : List Bool) :=
  encode w x ++ List.replicate (H - x.length * w.length) none

theorem testLen (w : List A) (T H : ℕ) (fit : T*w.length ≤ H)
    (x : List Bool) (len : x.length = T) : (test w H x).length = H := by
  rw [test,List.length_append,encLen,List.length_replicate,len,Nat.add_sub_of_le fit]

theorem testEq (w : List A) (H : ℕ) (x : List Bool) :
    erase (test w H x) = LT.Inv.blocks w (x.filter id).length := by
  rw [test,eraseAppend,erasePad,List.append_nil,encEq]

omit [Fintype Q] in
theorem testStable (M : Tester A Q S Ω) (o : Ω) (w : List A)
    (x y : List Bool) (le : x.length = y.length)
    (eq : M.run o (encode w x) = M.run o (encode w y)) (z : List Bool) :
    M.run o (encode w (x++z)) = M.run o (encode w (y++z)) := by
  have l : (encode w x).length = (encode w y).length := by rw [encLen,encLen,le]
  simpa only [encode, List.flatMap_append] using M.stable o _ _ l eq (encode w z)

theorem goodCube {p : List A → Q → Q → ℝ} {ε β : ℝ} {H : ℕ}
    (M : Tester A Q S Ω) (ok : Reliable p ε β H M)
    (w : List A) (T : ℕ) (fit : T*w.length ≤ H)
    (budget : 2^T * (Fintype.card Q : ℝ)^2 * β < 1) :
    ∃ o, ∀ x : List Bool, x.length = T → ∀ i j, Acc p ε M o (test w H x) i j := by
  let I := (Fin T → Bool) × Q × Q
  let good (o : Ω) (u : I) := Acc p ε M o (test w H (List.ofFn u.1)) u.2.1 u.2.2
  have all (u : I) : ∑ o, M.μ o * bit (¬good o u) ≤ β :=
    ok _ (testLen w T H fit _ (List.length_ofFn)) _ _
  have card : (Fintype.card I : ℝ) * β < 1 := by
    simpa [I,Fintype.card_fun, sq] using budget
  obtain ⟨o,ho⟩ := fixedTape M.μ M.nn M.total good β all card
  refine ⟨o,?_⟩
  intro x len i j
  let g (k : Fin T) := x.get (k.cast len.symm)
  have e : List.ofFn g = x := by
    apply List.ext_getElem
    · simp [len]
    · intro k hk hk'
      simp [g]
  have h := ho (g,i,j)
  change Acc p ε M o (test w H (List.ofFn g)) i j at h
  rw [e] at h
  exact h

def Separated (p : List A → Q → Q → ℝ) (ε : ℝ) (w : List A) (T : ℕ) : Prop :=
  ∀ a b : ℕ, b ≤ T → T ≤ 4*(b-a) →
    ∃ i j, 2 * ε < |(p (LT.Inv.blocks w a) i j : ℝ) / Fintype.card Q -
                         (p (LT.Inv.blocks w b) i j : ℝ) / Fintype.card Q|

theorem narrow {p : List A → Q → Q → ℝ} {ε : ℝ} {H T : ℕ}
    (M : Tester A Q S Ω) (w : List A) (sep : Separated p ε w T) (o : Ω)
    (ho : ∀ x : List Bool, x.length = T → ∀ i j, Acc p ε M o (test w H x) i j)
    (x y : List Bool) (hx : x.length = T) (hy : y.length = T)
    (e : M.run o (encode w x) = M.run o (encode w y)) :
    4*((x.filter id).length-(y.filter id).length) < T := by
  by_contra! gap
  obtain ⟨i,j,hij⟩ := sep _ _ ((List.length_filter_le _ _).trans hx.le) gap
  have e' : M.run o (test w H x) = M.run o (test w H y) := by
    rw [test,test,hx,hy]
    exact M.stable o _ _ (by rw [encLen,encLen,hx,hy]) e _
  have first := ho y hy i j
  have last := ho x hx i j
  unfold Acc at first last
  rw [testEq] at first
  rw [testEq,e',abs_sub_comm] at last
  apply hij.not_ge
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add first last)

variable [Fintype S] {p : List A → Q → Q → ℝ} {ε β : ℝ} {H T : ℕ}

theorem cubeLower (M : Tester A Q S Ω) (ok : Reliable p ε β H M)
    (w : List A) (sep : Separated p ε w T) (fit : T*w.length ≤ H)
    (budget : 2^T * (Fintype.card Q : ℝ)^2 * β < 1) :
    T ≤ 4 * Fintype.card S := by
  obtain ⟨o,ho⟩ := goodCube M ok w T fit budget
  exact Count.lower4 (fun x => M.run o (encode w x)) (testStable M o w) T
    (narrow M w sep o ho)

theorem cubeBits (M : Tester A Q S Ω) (ok : Reliable p ε β H M)
    (w : List A) (sep : Separated p ε w T) (fit : T*w.length ≤ H)
    (budget : 2^T * (Fintype.card Q : ℝ)^2 * β < 1)
    (B : ℕ) (bits : Fintype.card S ≤ 2^B) : Nat.log 2 T ≤ B+2 := by
  obtain ⟨o,ho⟩ := goodCube M ok w T fit budget
  exact Count.lower_bits T (fun x => M.run o (encode w x)) (testStable M o w)
    (narrow M w sep o ho) B bits

open LT.Input LT.Inv
variable [DecidableEq Q] [Nonempty Q] (P : A → Matrix Q Q ℝ)

omit [Nonempty Q] in
theorem toPower (w : List A) (n : ℕ) (i j : Q) :
    table P (blocks w n) i j = ((w.map P).prod ^ n) i j := by
  suffices u : ((blocks w n).map P).prod = (w.map P).prod^n by
    rw [table,u]
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks,List.map_append,List.prod_append,ih,pow_succ']

theorem byEntries (w : List A)
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2))
    (h : ∀ a b : ℕ, b ≤ T → T ≤ 4*(b-a) →
      ∃ i j, 1/(64*(Fintype.card Q : ℝ)) ≤
        |(((w.map P).prod^a) i j : ℝ) - (((w.map P).prod^b) i j : ℝ)|) :
    Separated (table P) ε w T := by
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  intro a b hb ab
  obtain ⟨i,j,hij⟩ := h a b hb ab
  refine ⟨i,j,?_⟩
  rw [toPower,toPower,← sub_div,abs_div, abs_of_pos hd]
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hij hd.le)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left tiny (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  norm_num

theorem radialWord (w : List A) (z : ℂ) (v : Q → ℂ) (hv : v ≠ 0)
    (eig : ∀ i, ∑ j, (table P w i j : ℂ) * v j = z * v i) (hz : ‖z‖ < 1)
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2))
    (lo : (1:ℝ)/5 ≤ T * (1-‖z‖)) (hi : T * (1-‖z‖) ≤ (1:ℝ)/4) (pos : 0 < T) :
    Separated (table P) ε w T :=
  byEntries P w tiny (fun a b hb ab => QSpec.radial _ z v hv eig hz T lo hi a b hb ab pos)

variable [Fintype A]

theorem largeCubes (sto : Stochastic P) (bad : ¬ Sem.RealLeaktight (table P))
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2)) (N : ℕ) :
    ∃ (T : ℕ) (w : List A), N ≤ T ∧ 0 < T ∧ Separated (table P) ε w T := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  have fail : ¬ Spec.UniformGap (table P) :=
    fun gap => bad (Sem.semantic_iff_real.mp (Closure.gapReverse s gap))
  let g : ℝ := 1/(4*((N:ℝ)+5))
  have hg : 0 < g := by unfold g; positivity
  have h : ¬ (∀ (w : List A) (z : ℂ) (v : Q → ℂ),
      v ≠ 0 → (∀ i, ∑ j, (table P w i j : ℂ) * v j = z * v i) →
      ‖z‖ < 1 → ‖z‖ ≤ 1-g) := fun a => fail ⟨g,hg,a⟩
  push Not at h
  obtain ⟨w,z,v,hv,eig,hz,near⟩ := h
  obtain ⟨T,nT,tpos,lo,hi⟩ := QSpec.chooseT N (1-‖z‖) (by linarith only [hz])
    (show 1-‖z‖ ≤ g by linarith only [near])
  exact ⟨T,w,nT,tpos,radialWord P w z v hv eig hz tiny lo hi tpos⟩

/-- No uniform bound on word length is needed for this quantifier order.
First demand a number of counting rounds; only then choose a horizon. -/
theorem everyLeak (sto : Stochastic P) (bad : ¬ Sem.RealLeaktight (table P))
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2)) (N : ℕ) :
    ∃ (T H₀ : ℕ), N ≤ T ∧ ∀ H ≥ H₀, ∀ β : ℝ, 2^T * (Fintype.card Q : ℝ)^2 * β < 1 →
      ∀ (U R : Type) [Fintype U] [Fintype R] (M : Tester A Q U R),
      Reliable (table P) ε β H M → T ≤ 4 * Fintype.card U := by
  obtain ⟨T,w,nT,_,sep⟩ := largeCubes P sto bad tiny N
  refine ⟨T,T*w.length,nT,?_⟩
  intro H fit β budget U R instU instR M ok
  exact cubeLower M ok w sep fit budget

end
end LT.Quant

namespace LT.Quant
open LT.Input LT.Inv
noncomputable section
variable {A Q S Ω : Type} [Fintype Q] [Fintype Ω] [Fintype S] {p : List A → Q → Q → ℝ}
  {ε β : ℝ} {T H : ℕ}

theorem regroup (w : List A) (k n : ℕ) : blocks (blocks w k) n = blocks w (k*n) := by
  have add (i j : ℕ) : blocks w (i+j) = blocks w i ++ blocks w j := by
    induction i with
    | zero => simp [blocks]
    | succ i ih => rw [Nat.succ_add,blocks,ih,blocks,List.append_assoc]
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks,ih,Nat.mul_succ, Nat.add_comm,add]

theorem shrink (w : List A) (k : ℕ) (hi : Separated p ε w (k*T)) :
    Separated p ε (blocks w k) T := by
  intro a b hb ab
  rw [regroup,regroup]
  apply hi _ _ (Nat.mul_le_mul_left k hb)
  rw [← Nat.mul_sub, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ab

/-- The confidence requirement can be chosen before the word or horizon.
No polynomial or analytic word-length estimate is assumed here. -/
theorem exactRounds [Fintype A] [DecidableEq Q] [Nonempty Q]
    (P : A → Matrix Q Q ℝ) (sto : Stochastic P) (bad : ¬ Sem.RealLeaktight (table P))
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2)) (T : ℕ) (pos : 0 < T) :
    ∃ w, Separated (table P) ε w T := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  have fail : ¬ Spec.UniformGap (table P) :=
    fun gap => bad (Sem.semantic_iff_real.mp (Closure.gapReverse s gap))
  have tp : (0:ℝ) < T := Nat.cast_pos.mpr pos
  let g : ℝ := 1 / (20*T)
  have hg : 0 < g := by unfold g; positivity
  have h : ¬ (∀ (w : List A) (z : ℂ) (v : Q → ℂ),
      v ≠ 0 → (∀ i, ∑ j, (table P w i j : ℂ) * v j = z * v i) →
      ‖z‖ < 1 → ‖z‖ ≤ 1-g) := fun a => fail ⟨g,hg,a⟩
  push Not at h
  obtain ⟨w,z,v,hv,eig,hz,near⟩ := h
  have sm : (T:ℝ)*(1-‖z‖) ≤ 1/(4*((0:ℕ):ℝ)+20) := by
    have a : 1-‖z‖ ≤ 1 / (20*(T:ℝ)) := by change _ ≤ g; linarith only [near]
    have b := (le_div_iff₀ (by positivity : 0 < 20*(T:ℝ))).mp a
    norm_num
    linarith only [b]
  obtain ⟨k,_,kp,lo,hi⟩ := QSpec.chooseT 0 _ (mul_pos tp (sub_pos.mpr hz))
    (by norm_num at sm ⊢; exact sm)
  refine ⟨blocks w k,shrink w k (radialWord P w z v hv eig hz tiny ?_ ?_ (Nat.mul_pos kp pos))⟩
  · rw [Nat.cast_mul,mul_assoc]; exact lo
  · rw [Nat.cast_mul,mul_assoc]; exact hi

theorem confidenceFirst [Fintype A] [DecidableEq Q] [Nonempty Q]
    (P : A → Matrix Q Q ℝ) (sto : Stochastic P) (bad : ¬ Sem.RealLeaktight (table P))
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2)) (T : ℕ) (pos : 0 < T) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ β : ℝ, 2^T * (Fintype.card Q : ℝ)^2 * β < 1 →
      ∀ (U R : Type) [Fintype U] [Fintype R] (M : Tester A Q U R),
      Reliable (table P) ε β H M → ∀ B : ℕ, Fintype.card U ≤ 2^B → Nat.log 2 T ≤ B+2 := by
  obtain ⟨w,sep⟩ := exactRounds P sto bad tiny T pos
  refine ⟨T*w.length,?_⟩
  intro H fit β budget U R instU instR M ok
  exact cubeBits M ok w sep fit budget

/-- A computable sufficient length scale. The logarithm here has base two. -/
def Levels (p : List A → Q → Q → ℝ) (ε : ℝ) (h C N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∃ (w : List A) (T : ℕ), N ≤ T ∧ T ≤ C*N ∧
    w.length ≤ C*(Nat.log 2 N + 1)^h ∧ Separated p ε w T

theorem atScale {h C N₀ : ℕ} (family : Levels p ε h C N₀)
    (M : Tester A Q S Ω) (ok : Reliable p ε β H M)
    (N : ℕ) (start : N₀ ≤ N)
    (fit : (C*N)*(C*(Nat.log 2 N+1)^h) ≤ H)
    (nonneg : 0 ≤ β) (budget : 2^(C*N) * (Fintype.card Q : ℝ)^2 * β < 1)
    (B : ℕ) (bits : Fintype.card S ≤ 2^B) : Nat.log 2 N ≤ B+2 := by
  obtain ⟨w,T,lo,hi,len,sep⟩ := family N start
  have b : (2:ℝ)^T * (Fintype.card Q : ℝ)^2 * β < 1 := by
    apply lt_of_le_of_lt _ budget
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (sq_nonneg _)) nonneg
  exact (Nat.log_monotone lo).trans
    (cubeBits M ok w sep ((Nat.mul_le_mul hi len).trans fit) b B bits)

/-- The exponent R is a dyadic reliability budget. β=0 is allowed. -/
theorem minBound {h C N₀ : ℕ} (family : Levels p ε h C N₀) (_cp : 0 < C)
    (M : Tester A Q S Ω) (ok : Reliable p ε β H M)
    (R : ℕ) (bn : 0 ≤ β) (budget : 2^R * (Fintype.card Q : ℝ)^2 * β < 1)
    (B : ℕ) (bits : Fintype.card S ≤ 2^B) :
    Nat.log 2 (min (H / (C*C*(Nat.log 2 H+1)^h)) (R/C)) ≤ B+2+Nat.log 2 N₀ := by
  let L := (Nat.log 2 H + 1)^h
  let N := min (H / (C*C*L)) (R/C)
  change Nat.log 2 N ≤ _
  by_cases start : N₀ ≤ N
  · have nH : N ≤ H := (min_le_left _ _).trans (Nat.div_le_self _ _)
    have nR : C*N ≤ R := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ (min_le_right _ _)
    have fit : (C*N)*(C*(Nat.log 2 N+1)^h) ≤ H := by
      calc
        _ ≤ C*N*(C*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_monotone nH) _) _))
        _ = N*(C*C*L) := by ring
        _ ≤ H := Nat.mul_le_of_le_div _ _ _ (min_le_left _ _)
    have bu : (2:ℝ)^(C*N)*(Fintype.card Q : ℝ)^2*β < 1 := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) nR) (sq_nonneg _)) bn) budget
    exact (atScale family M ok N start fit bn bu B bits).trans (Nat.le_add_right _ _)
  · exact (Nat.log_monotone (le_of_not_ge start)).trans (Nat.le_add_left _ _)

theorem exactBound {h C N₀ : ℕ} (family : Levels p ε h C N₀) (cp : 0 < C)
    (M : Tester A Q S Ω) (ok : Reliable p ε 0 H M)
    (B : ℕ) (bits : Fintype.card S ≤ 2^B) :
    Nat.log 2 (H / (C*C*(Nat.log 2 H+1)^h)) ≤ B+2+Nat.log 2 N₀ := by
  have lower := minBound family cp M ok (H*C) le_rfl (by simp) B bits
  rw [Nat.mul_div_cancel _ cp,min_eq_left (Nat.div_le_self _ _)] at lower
  exact lower

end
end LT.Quant

namespace LT.Quant
open Input
variable {A Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {ε : ℝ}

def Dyadic (P : A → Matrix Q Q ℝ) : Prop :=
  ∀ k : ℕ, ∃ (w : List A) (z : ℂ) (v : Q → ℂ), w.length = k+3 ∧ v ≠ 0 ∧
    (∀ i, ∑ j, (((w.map P).prod i j : ℝ) : ℂ) * v j = z * v i) ∧
    (2:ℝ)^k * ‖1-z‖ = 1/4 ∧ ‖z‖ < 1

theorem dyadicLevels {P : A → Matrix Q Q ℝ} (rich : Dyadic P)
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2)) :
    Levels (table P) ε 1 4 1 := by
  intro N hN
  let k := Nat.log 2 N + 1
  have Tp : 0 < (2:ℕ)^k := by positivity
  obtain ⟨w,z,v,len,hv,eig,eq,_⟩ := rich k
  have nh : 2^k ≤ 4*N := by
    have e := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    unfold k
    rw [pow_succ]
    omega
  refine ⟨w,2^k,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le,nh,?_,?_⟩
  · rw [len,pow_one]
    unfold k
    omega
  apply byEntries P w tiny
  intro a b hb gap
  have e : ((2^k : ℕ) : ℝ) * ‖1-z‖ = 1/4 := by simpa using eq
  exact QSpec.separate _ z v hv eig _ (by rw [e]; norm_num) e.le a b hb gap Tp

theorem dyadicLeak [Fintype A] {P : A → Matrix Q Q ℝ}
    (sto : Stochastic P) (rich : Dyadic P) : ¬ Sem.RealLeaktight (table P) := by
  intro safe
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  obtain ⟨γ,hγ,unif⟩ := (Closure.gapIff s).mpr (Sem.semantic_iff_real.mpr safe)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1:ℝ)/4/γ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨w,z,v,_,hv,eig,eq,hz⟩ := rich k
  have back : γ ≤ ‖1-z‖ := by
    have x := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at x
    linarith only [x,unif w z v hv eig hz]
  have strict := (div_lt_iff₀ hγ).mp hk
  exact strict.not_ge ((mul_le_mul_of_nonneg_left back (by positivity : (0:ℝ) ≤ 2^k)).trans eq.le)

end LT.Quant


/-! Uniform finite-horizon upper bounds for the single-charge probe.
Matrices below are unnormalised by the number of initial diagonal states.
The only division by that number occurs in the readout. -/
namespace LT.Rounding
open LT.Input LT.Probe
noncomputable section

variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable (P : A → Matrix Q Q ℝ)

abbrev Payload (Q X : Type) := (Q → Q → X) ⊕ X
abbrev Store (Q : Type) (N : ℕ) := Payload Q (Fin (N+1))

omit [Nonempty Q] in
theorem cardStore (N : ℕ) :
    Fintype.card (Store Q N) =
      (N+1)^(Fintype.card Q * Fintype.card Q) + (N+1) := by
  simp only [Store,Payload,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,pow_mul]

private def snap (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min N ⌊x*N⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

private def decode {N : ℕ} (x : Fin (N+1)) : ℝ := (x.val:ℝ) / N

private theorem snapOk (N : ℕ) (hn : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ decode (snap N x) ∧ decode (snap N x) ≤ x ∧ x - decode (snap N x) ≤ 1 / N := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have h : 0 ≤ x*N := mul_nonneg hx hp.le
  have hfloor : ⌊x*N⌋₊ ≤ N := by
    exact Nat.cast_le.mp ((Nat.floor_le h).trans (mul_le_of_le_one_left hp.le hx'))
  simp only [decode,snap,min_eq_right hfloor]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_iff₀ hp).mpr (Nat.floor_le h), ?_⟩
  rw [sub_le_iff_le_add,←add_div]
  apply (le_div_iff₀ hp).mpr
  rw [add_comm]
  exact (Nat.lt_floor_add_one _).le

private def lift {X Y : Type} (f : X → Y) : Payload Q X → Payload Q Y
  | .inl u => .inl (fun i j => f (u i j))
  | .inr v => .inr (f v)

private def tick : Payload Q ℝ → Event A Q → Payload Q ℝ
  | .inl u, .inl none => .inl u
  | .inl u, .inl (some a) => .inl (fun i j => ∑ k, u i k * (P a k j : ℝ))
  | .inl u, .inr (i,j) => .inr (u i j)
  | .inr v, _ => .inr v

private def start : Payload Q ℝ := .inl (fun i j => (table P [] i j : ℝ))

private def readOut : Payload Q ℝ → ℝ
  | .inl _ => 0
  | .inr v => v / Fintype.card Q

private def Close (b : ℝ) : Payload Q ℝ → Payload Q ℝ → Prop
  | .inl u, .inl v =>
      (∀ i j, 0 ≤ v i j ∧ v i j ≤ u i j) ∧
      (∀ i, ∑ j, u i j = 1) ∧ (∀ i, ∑ j, (u i j - v i j) ≤ b)
  | .inr u, .inr v => 0 ≤ v ∧ v ≤ u ∧ u ≤ 1 ∧ u-v ≤ b
  | _, _ => False

omit [DecidableEq Q] [Nonempty Q] in
private theorem totalCast (f : Q → ℝ) (one : ∑ j, f j = 1) :
    (∑ j, (f j : ℝ)) = 1 := by
  change (∑ j, RingHom.id ℝ (f j)) = 1
  rw [← map_sum, one, map_one]

omit [DecidableEq Q] [Nonempty Q] in
private theorem rowCap (u : Q → Q → ℝ) (nn : ∀ i j, 0 ≤ u i j)
    (mass : ∀ i, ∑ j, u i j = 1) (i j : Q) : u i j ≤ 1 := by
  exact (Finset.single_le_sum (s := Finset.univ) (f := u i)
    (fun k _ => nn i k) (Finset.mem_univ j)).trans_eq (mass i)

omit [Nonempty Q] in
private theorem initial (ok : Stochastic P) : Close 0 (start P) (start P) := by
  refine ⟨fun i j => ⟨id ((row P ok [] i).1 j),le_rfl⟩,?_,?_⟩
  · intro i
    exact totalCast _ (row P ok [] i).2
  · intro i
    simp

omit [DecidableEq Q] [Nonempty Q] in
private theorem tickOk (ok : Stochastic P) (a : Event A Q) {u v : Payload Q ℝ}
    {b : ℝ} (h : Close b u v) : Close b (tick P u a) (tick P v a) := by
  cases u with
  | inr u =>
    cases v with
    | inl v => exact False.elim h
    | inr v => exact h
  | inl u =>
    cases v with
    | inr v => exact False.elim h
    | inl v =>
      obtain ⟨e,t,m⟩ := h
      cases a with
      | inr ij =>
        obtain ⟨i,j⟩ := ij
        have c := rowCap u (fun a b => (e a b).1.trans (e a b).2) t i j
        refine ⟨(e i j).1,(e i j).2,c,?_⟩
        exact (Finset.single_le_sum (s := Finset.univ) (f := fun k => u i k-v i k)
          (fun k _ => sub_nonneg.mpr (e i k).2) (Finset.mem_univ j)).trans (m i)
      | inl a =>
        cases a with
        | none => exact ⟨e,t,m⟩
        | some a =>
          have nn (k j : Q) : (0:ℝ) ≤ P a k j := id (ok.1 a k j)
          have full (k : Q) : (∑ j, (P a k j : ℝ)) = 1 := totalCast _ (ok.2 a k)
          have total (x : Q → ℝ) :
              (∑ j, ∑ k, x k * (P a k j : ℝ)) = ∑ k, x k := by
            rw [Finset.sum_comm]
            simp only [←Finset.mul_sum,full,mul_one]
          refine ⟨fun i j => ⟨?_,?_⟩,fun i => (total (u i)).trans (t i),?_⟩
          · exact Finset.sum_nonneg (fun k _ => mul_nonneg (e i k).1 (nn k j))
          · exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
              (e i k).2 (nn k j))
          · intro i
            rw [Finset.sum_sub_distrib,total,total,←Finset.sum_sub_distrib]
            exact m i

omit [DecidableEq Q] in
private theorem roundOk (N : ℕ) (hn : 0 < N)
    {u v : Payload Q ℝ} {b : ℝ} (h : Close b u v) :
    Close (b + Fintype.card Q * (1/(N:ℝ))) u (lift decode (lift (snap N) v)) := by
  cases u with
  | inr u =>
    cases v with
    | inl v => exact False.elim h
    | inr v =>
      obtain ⟨pos,le,cap,err⟩ := h
      obtain ⟨p,l,e⟩ := snapOk N hn pos (le.trans cap)
      refine ⟨p,l.trans le,cap,?_⟩
      have q : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
      have qe := le_mul_of_one_le_left (div_nonneg (zero_le_one' ℝ) (Nat.cast_nonneg N)) q
      change u - decode (snap N v) ≤ _
      linarith only [err,e,qe]
  | inl u =>
    cases v with
    | inr v => exact False.elim h
    | inl v =>
      obtain ⟨e,t,m⟩ := h
      have point (i j : Q) := snapOk N hn (e i j).1
        ((e i j).2.trans (rowCap u (fun k l => (e k l).1.trans (e k l).2) t i j))
      refine ⟨fun i j => ⟨(point i j).1,(point i j).2.1.trans (e i j).2⟩,t,?_⟩
      intro i
      have localErr (j : Q) : u i j - decode (snap N (v i j)) ≤
          (u i j - v i j) + 1/(N:ℝ) := by
        linarith only [(point i j).2.2]
      have h' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => localErr j)
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h'
      exact h'.trans (add_le_add_left (m i) _)

omit [DecidableEq Q] [Nonempty Q] in
private theorem suffixOk (ok : Stochastic P) (z : List (Event A Q)) {u v : Payload Q ℝ}
    {b : ℝ} (h : Close b u v) :
    Close b (z.foldl (tick P) u) (z.foldl (tick P) v) := by
  induction z generalizing u v with
  | nil => exact h
  | cons a z ih => exact ih (tickOk P ok a h)

omit [DecidableEq Q] in
private theorem readOk {u v : Payload Q ℝ} {b ε : ℝ} (he : 0 < ε)
    (bound : b ≤ ε * Fintype.card Q) (h : Close b u v) :
    |readOut u - readOut v| ≤ ε := by
  cases u with
  | inl u =>
    cases v with
    | inr v => exact False.elim h
    | inl v => simpa only [readOut,sub_self,abs_zero] using he.le
  | inr u =>
    cases v with
    | inl v => exact False.elim h
    | inr v =>
      obtain ⟨_,le,_,loss⟩ := h
      have hq : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
      rw [readOut,readOut,←sub_div,abs_div,abs_of_pos hq,
        abs_of_nonneg (sub_nonneg.mpr le)]
      exact (div_le_iff₀ hq).mpr (loss.trans bound)

/-- Exact expectation, only used to state the specification. -/
def bill (x : List (Event A Q)) : ℝ := readOut (x.foldl (tick P) (start P))

omit [Nonempty Q] in
private theorem before (x : List (Option A)) :
    (pre Q x).foldl (tick P) (start P) = .inl (fun i j => (table P (erase x) i j : ℝ)) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    have h : pre Q (x ++ [a]) = pre Q x ++ [.inl a] := by
      simp only [pre,List.map_append,List.map_cons,List.map_nil]
    rw [h,List.foldl_append,ih,eraseAppend,List.foldl_cons,List.foldl_nil]
    cases a with
    | none =>
      change _ = Sum.inl (fun i j => (table P (erase x ++ []) i j : ℝ))
      rw [List.append_nil]; rfl
    | some a =>
      change Sum.inl _ = Sum.inl (fun i j => (table P (erase x ++ [a]) i j : ℝ))
      congr 1
      funext i j
      simp only [table,List.map_append,List.map_cons,List.map_nil,List.prod_append,
        List.prod_cons,List.prod_nil,mul_one,Matrix.mul_apply]

omit [Nonempty Q] in
theorem bill_pre (x : List (Option A)) : bill P (pre Q x) = 0 := by
  rw [bill,before]; rfl

omit [Nonempty Q] in
theorem bill_charge (x : List (Option A)) (i j : Q) (z : List (Event A Q)) :
    bill P (pre Q x ++ .inr (i,j) :: z) =
      (table P (erase x) i j : ℝ)/Fintype.card Q := by
  have frozen (t : ℝ) : z.foldl (tick P) (.inr t) = .inr t := by
    induction z with
    | nil => rfl
    | cons a z ih => exact ih
  rw [bill,List.foldl_append,before,List.foldl_cons]
  exact congrArg readOut (frozen _)

private def upd (N : ℕ) (s : Store Q N) (a : Event A Q) : Store Q N :=
  lift (snap N) (tick P (lift decode s) a)

private def run (N : ℕ) (x : List (Event A Q)) : Store Q N :=
  x.foldl (upd P N) (lift (snap N) (start P))

private theorem onlineInvariant (ok : Stochastic P) (N : ℕ) (hn : 0 < N)
    (x : List (Event A Q)) :
    Close (((x.length:ℝ)+1) * (Fintype.card Q * (1/(N:ℝ))))
      (x.foldl (tick P) (start P)) (lift decode (run P N x)) := by
  induction x using List.reverseRecOn with
  | nil =>
    simpa only [List.length_nil,Nat.cast_zero,zero_add,one_mul,List.foldl_nil,run] using
      roundOk N hn (initial P ok)
  | append_singleton x a ih =>
    have update : run P N (x++[a]) = upd P N (run P N x) a := by
      simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,update,
      List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,
      add_mul _ (1:ℝ),one_mul]
    exact roundOk N hn (tickOk P ok a ih)

def grid (H : ℕ) (ε : ℝ) : ℕ := ⌈((H:ℝ) + 1)/ε⌉₊

theorem grid_pos (H : ℕ) {ε : ℝ} (he : 0 < ε) : 0 < grid H ε :=
  Nat.ceil_pos.mpr (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg H) zero_lt_one) he)

private theorem budget (H : ℕ) {ε : ℝ} (he : 0 < ε) (k : ℕ) (hk : k ≤ H)
    (n : ℕ) : ((k:ℝ)+1) * ((n:ℝ)*(1/(grid H ε:ℝ))) ≤ ε * n := by
  have hg : 0 < (grid H ε:ℝ) := Nat.cast_pos.mpr (grid_pos H he)
  have a : (k:ℝ)+1 ≤ (grid H ε:ℝ) * ε :=
    (add_le_add_left (Nat.cast_le.mpr hk) 1).trans ((div_le_iff₀ he).mp (Nat.le_ceil _))
  have d : ((k:ℝ)+1)/(grid H ε:ℝ) ≤ ε := (div_le_iff₀ hg).mpr (by rw [mul_comm]; exact a)
  rw [← mul_assoc,mul_one_div,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _)

/-- The online scheme has a bounded time-independent alphabet of registers for each H.
The function has to be correct at every length up to H and remains frozen at a charge
apart from repeated application of the (idempotent) grid map. -/
theorem online (ok : Stochastic P) (H : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (f : List (Event A Q) → Store Q (grid H ε))
      (step : Store Q (grid H ε) → Event A Q → Store Q (grid H ε))
      (out : Store Q (grid H ε) → ℝ),
      (∀ x a, f (x ++ [a]) = step (f x) a) ∧
      ∀ x, x.length ≤ H → |bill P x - out (f x)| ≤ ε := by
  refine ⟨run P _,upd P _,fun u => readOut (lift decode u),?_,?_⟩
  · intro x a
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  · intro x hx
    exact readOk he (budget H he _ hx (Fintype.card Q)) (onlineInvariant P ok _ (grid_pos H he) x)

/-- Same pre-query and post-query quantifiers as SingleCharge, with a size bound
depending on H instead of a universal constant. -/
theorem singleAt (ok : Stochastic P) (H : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (f : List (Event A Q) → Store Q (grid H ε))
      (step : Store Q (grid H ε) → Event A Q → Store Q (grid H ε))
      (out : Store Q (grid H ε) → ℝ),
      (∀ x a, f (x ++ [a]) = step (f x) a) ∧
      (∀ x, x.length ≤ H → |out (f (pre Q x))| ≤ ε) ∧
      ∀ x i j z, x.length + 1 + z.length ≤ H →
        |(table P (erase x) i j : ℝ)/Fintype.card Q -
          out (f (pre Q x ++ Sum.inr (i,j) :: z))| ≤ ε := by
  obtain ⟨f,step,out,h,g⟩ := online P ok H he
  refine ⟨f,step,out,h,?_,?_⟩
  · intro x hx
    have a := g (pre Q x) (by simpa only [pre,List.length_map] using hx)
    simpa only [bill_pre,zero_sub,abs_neg] using a
  · intro x i j z hx
    rw [← bill_charge P x i j z]
    apply g
    simp only [List.length_append,List.length_cons,pre,List.length_map]
    omega

/-- One-shot compression of any history. The decoder can inspect an arbitrary
suffix, including a suffix with many queries or none at all. -/
theorem sealed (ok : Stochastic P) {ε : ℝ} (he : 0 < ε) :
    ∃ (encode : List (Event A Q) → Store Q (grid 0 ε))
      (reader : Store Q (grid 0 ε) → List (Event A Q) → ℝ),
      ∀ x z, |bill P (x++z) - reader (encode x) z| ≤ ε := by
  refine ⟨fun x => lift (snap _) (x.foldl (tick P) (start P)),
    fun y z => readOut (z.foldl (tick P) (lift decode y)),?_⟩
  intro x z
  have exactX := suffixOk P ok x (initial P ok)
  have approxX := roundOk _ (grid_pos 0 he) exactX
  have h := suffixOk P ok z approxX
  have b : (0:ℝ) + Fintype.card Q * (1/(grid 0 ε:ℝ)) ≤ ε * Fintype.card Q := by
    simpa only [Nat.cast_zero,zero_add,one_mul] using budget 0 he 0 le_rfl (Fintype.card Q)
  rw [bill,List.foldl_append]
  exact readOk he b h

end
end LT.Rounding

namespace LT.Rounding
variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem grid_width (H : ℕ) {ε : ℝ} (_he : 0 < ε) :
    grid H ε + 1 ≤ (H+1) * (grid 0 ε + 1) := by
  have c : (1:ℝ) / ε ≤ (grid 0 ε : ℝ) := by
    simpa only [grid,Nat.cast_zero,zero_add] using Nat.le_ceil ((((0:ℕ):ℝ)+1)/ε)
  have h : grid H ε ≤ (H+1)*grid 0 ε := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,←mul_one_div]
    exact mul_le_mul_of_nonneg_left c (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Exact cardinal upper bound in bits. -/
theorem logWidth (H : ℕ) {ε : ℝ} (he : 0 < ε) :
    Fintype.card (Store Q (grid H ε)) ≤
      2^(1+(Nat.log 2 (H+1)+1 + (Nat.log 2 (grid 0 ε + 1)+1)) *
        (Fintype.card Q * Fintype.card Q)) := by
  let n := grid H ε + 1
  let d := Fintype.card Q * Fintype.card Q
  have pd : 0 < d := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have h : n ≤ 2^(Nat.log 2 (H+1)+1 + (Nat.log 2 (grid 0 ε+1)+1)) := by
    apply (grid_width H he).trans
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have nd : n ≤ n ^ d := Nat.le_self_pow (by omega) n
  rw [cardStore,pow_add,pow_one,pow_mul 2,two_mul]
  exact Nat.add_le_add (Nat.pow_le_pow_left h _) (nd.trans (Nat.pow_le_pow_left h _))

end LT.Rounding




namespace LT.Quant
open LT.Input LT.QSpec
noncomputable section
variable {A Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {ε : ℝ}

def realWord (P : A → Matrix Q Q ℝ) (w : List A) : Matrix Q Q ℝ :=
  Matrix.of (fun i j => (table P w i j : ℝ))

omit [Nonempty Q] in
theorem castPower (P : A → Matrix Q Q ℝ) (w : List A) (m : ℕ) (i j : Q) :
    (realWord P w ^ m) i j = (((w.map P).prod ^ m) i j : ℝ) := by
  induction m generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    change _ = (RingHom.id ℝ) (∑ k, (w.map P).prod i k * ((w.map P).prod^m) k j)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ih,map_mul]
    rfl

/-- A finite certificate at scale N. The witnesses and the crossing index can
all depend on N. The separation task itself is not assumed. -/
def Profile (P : A → Matrix Q Q ℝ) (h C N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∃ (L : ℕ) (Δ : ℕ → ℝ),
    (∀ k, 0 < Δ k) ∧ (∀ k, Δ k ≤ C * Δ (k+1)) ∧
    1 / (4*(N:ℝ)) < Δ 0 ∧ Δ L ≤ 1 / (4*(N:ℝ)) ∧
    ∀ j ≤ L, ∃ (w : List A) (Y : Matrix Q Q ℝ) (z : ℂ) (v : Q → ℂ) (δ : ℝ),
      w.length ≤ C * (Nat.log 2 N + 1)^h ∧ Rows Y ∧ v ≠ 0 ∧
      (∀ i, ∑ k, (Y i k : ℂ)*v k = z*v i) ∧ Δ j = ‖1-z‖ ∧
      0 ≤ δ ∧ (∀ i, ∑ k, |realWord P w i k - Y i k| ≤ δ) ∧
      C*(N:ℝ)*δ ≤ 1/(128*(Fintype.card Q:ℝ))

theorem profileLevels {P : A → Matrix Q Q ℝ} (sto : Stochastic P)
    {h C N₀ : ℕ} (pr : Profile P h C N₀)
    (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2)) :
    Levels (table P) ε h C (max 5 N₀) := by
  intro N hn
  obtain ⟨L,Δ,pos,adj,a,b,pick⟩ := pr N (le_of_max_le_right hn)
  obtain ⟨j,T,jL,nt,tn,lo,hi⟩ := crossing Δ C N L (le_of_max_le_left hn) pos adj a b
  obtain ⟨w,Y,z,v,δ,len,hy,hv,eig,hz,d0,approx,δb⟩ := pick j jL
  rw [hz] at lo hi
  refine ⟨w,T,nt,by exact_mod_cast tn,len,byEntries P w tiny ?_⟩
  intro u v' hv' far
  have hx : Rows (realWord P w) := by
    constructor
    · intro i k
      change (0:ℝ) ≤ (table P w i k : ℝ)
      exact_mod_cast (row P sto w i).1 k
    · intro i
      change ∑ k, (table P w i k : ℝ) = 1
      exact_mod_cast (row P sto w i).2
  have hT : 0 < T := lt_of_lt_of_le (by omega : 0 < N) nt
  simpa only [castPower] using separateNear (realWord P w) Y hx hy z v hv eig T lo hi δ d0 approx
    ((mul_le_mul_of_nonneg_right tn d0).trans δb) u v' hv' far hT

end
end LT.Quant




/-! Real initial distributions, reachable representatives and a certified interval
for the supremum of acceptance probabilities. -/
namespace LT.Value
open LT.Lower LT.Sem
noncomputable section

variable {A Q : Type} [Fintype Q] {p : Table A Q} {qs : List Q} {d : ℝ}

def score (p : Table A Q) (qs : List Q) (α : Q → ℝ) (F : Q → Prop) (w : List A) : ℝ :=
  ∑ i, α i * (mean (p w i) (indicator F).val qs : ℝ)

private theorem atMostOne (s : System p qs d) (α : Q → ℝ) (nn : ∀ i, 0 ≤ α i)
    (unit : ∑ i, α i = 1) (F : Q → Prop) (w : List A) : score p qs α F w ≤ 1 := by
  have h (i : Q) : mean (p w i) (indicator F).val qs ≤ 1 := by
    have e : ∀ j, 0 < p w i j → (indicator F).val j ≤ 1 := by
      intro j _
      simp only [indicator]
      split <;> norm_num
    simpa only [s.unitMass,mul_one] using rowCeiling qs (s.nn w i) 1 e
  exact (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_of_le_one_right (nn i) (by exact_mod_cast h i))).trans_eq unit

/-- One machine and one choice of representatives for all real initial distributions
and all accepting sets. The representatives return to the same state. -/
theorem mixed (s : System p qs d) (safe : RealLeaktight p) (ε : ℝ) (he : 0 < ε) :
    ∃ M : Machine A, ∃ r : M.Q → List A,
      (∀ w, M.run (r (M.run w)) = M.run w) ∧
      ∀ α : Q → ℝ, (∀ i, 0 ≤ α i) → (∑ i, α i) = 1 → ∀ F w,
        |score p qs α F w - score p qs α F (r (M.run w))| < ε := by
  obtain ⟨t,ht,small⟩ := exists_between he
  obtain ⟨M,r,back,good⟩ := semantic_tests s (semantic_iff_real.mpr safe)
    t (id ht)
  refine ⟨M,r,back,?_⟩
  intro α nn unit F w
  let f := fun v i => (mean (p v i) (indicator F).val qs : ℝ)
  have point (i : Q) : |f w i - f (r (M.run w)) i| ≤ (t:ℝ) := by
    obtain ⟨lo,hi⟩ := good w i (indicator F)
    unfold f
    exact abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩
  unfold score
  rw [← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt _ small
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have b (i : Q) : |α i*f w i - α i*f (r (M.run w)) i| ≤ α i * t := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (nn i)]
    exact mul_le_mul_of_nonneg_left (point i) (nn i)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)).trans_eq
    (by rw [← Finset.sum_mul,unit,one_mul])

theorem mixedRegular (s : System p qs d) (safe : RealLeaktight p) (α : Q → ℝ)
    (nn : ∀ i, 0 ≤ α i) (unit : ∑ i, α i = 1) (F : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    RealSeparates (score p qs α F) x y := by
  obtain ⟨M,r,_,good⟩ := mixed s safe _ (half_pos hy)
  let f := score p qs α F
  refine ⟨fun w => x+y/2 < f (r (M.run w)), ⟨M,?_⟩, ?_, ?_⟩
  · intro a b eq
    dsimp only
    rw [eq]
  · intro w h
    change x+y/2 < score p qs α F (r (M.run w))
    linarith only [h,(abs_lt.mp (good α nn unit F w)).2]
  · intro w h
    change x+y/2 < score p qs α F (r (M.run w)) at h
    linarith only [h,(abs_lt.mp (good α nn unit F w)).1]

theorem stochasticStart (s : System p qs d) (safe : RealLeaktight p) (α : Q → ℝ)
    (nn : ∀ i, 0 ≤ α i) (unit : ∑ i, α i = 1) (F : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    RealSeparates (fun w => ((∑ i, α i * mean (p w i) (indicator F).val qs : ℝ) : ℝ)) x y := by
  have eq : (fun w => ((∑ i, α i * mean (p w i) (indicator F).val qs : ℝ) : ℝ)) =
      score p qs (fun i => α i) F := by
    funext w
    change RingHom.id ℝ (∑ i, α i * mean (p w i) (indicator F).val qs) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => map_mul (RingHom.id ℝ) _ _)
  rw [eq]
  apply mixedRegular s safe _ (fun i => id (nn i)) _ F x y hy
  change (∑ i, RingHom.id ℝ (α i)) = 1
  rw [← map_sum,unit,map_one]

/-- A nonempty finite collection of reachable representatives, an attaining
word, and an interval containing the value. No isolated threshold is assumed. -/
theorem valueInterval (s : System p qs d) (safe : RealLeaktight p) (α : Q → ℝ)
    (nn : ∀ i, 0 ≤ α i) (unit : ∑ i, α i = 1) (F : Q → Prop) (ε : ℝ) (he : 0 < ε) :
    ∃ M : Machine A, ∃ r : M.Q → List A, ∃ W : Finset (List A), ∃ v ∈ W,
      (∀ w, M.run (r (M.run w)) = M.run w) ∧
      (∀ u, u ∈ W ↔ ∃ w, r (M.run w) = u) ∧
      (∀ u ∈ W, score p qs α F u ≤ score p qs α F v) ∧
      (∀ w, score p qs α F w < score p qs α F v + ε) ∧
      score p qs α F v ≤ sSup (Set.range (score p qs α F)) ∧
      sSup (Set.range (score p qs α F)) ≤ min 1 (score p qs α F v + ε) := by
  classical
  obtain ⟨M,r,back,good⟩ := mixed s safe ε he
  let f := score p qs α F
  let W := M.states.toFinset.image (fun q => r (M.run (r q)))
  have iffW (u : List A) : u ∈ W ↔ ∃ w, r (M.run w) = u := by
    constructor
    · intro hu
      obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hu
      exact ⟨r q,hq⟩
    · rintro ⟨w,rfl⟩
      exact Finset.mem_image.mpr ⟨M.run w, by simp [M.full], by rw [back]⟩
  have ne : W.Nonempty := ⟨r (M.run []), (iffW _).mpr ⟨[],rfl⟩⟩
  obtain ⟨v,hv,maximal⟩ := Finset.exists_max_image W f ne
  have bound (w : List A) : f w < f v + ε := by
    have hit := maximal (r (M.run w)) ((iffW _).mpr ⟨w,rfl⟩)
    have small : f w - f (r (M.run w)) < ε := (abs_lt.mp (good α nn unit F w)).2
    linarith only [hit,small]
  have ceiling : ∀ u ∈ Set.range f, u ≤ 1 := by
    rintro _ ⟨w,rfl⟩
    exact atMostOne s α nn unit F w
  refine ⟨M,r,W,v,hv,back,iffW,maximal,bound,
    le_csSup (show BddAbove (Set.range f) from ⟨1,ceiling⟩) ⟨v,rfl⟩,
    le_min (csSup_le (Set.range_nonempty f) ceiling) ?_⟩
  apply csSup_le (Set.range_nonempty f)
  rintro _ ⟨w,rfl⟩
  exact (bound w).le

end
end LT.Value

namespace LT.Paths
open LT.QSpec LT.Graph Filter Topology
noncomputable section
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem clipMean (w f : Q → ℝ) (nn : ∀ k, 0 ≤ w k) (sum : ∑ k, w k = 1)
    (j : Q) {b c : ℝ} (hj : 0 < w j) (hb : b ≤ w j) (h : ∀ k, 0 < w k → f k ≤ c) :
    ∑ k, w k * f k ≤ (1-b)*c + b*f j := by
  let a : Q → ℝ := fun k => w k - if k = j then b else 0
  have ha (k : Q) : a k * f k ≤ a k * c := by
    by_cases hk : k = j
    · subst k
      simp only [a,ite_true]
      exact mul_le_mul_of_nonneg_left (h j hj) (sub_nonneg.mpr hb)
    · simp only [a,ite_eq_right hk,sub_zero]
      rcases (nn k).eq_or_lt with eq | lt
      · simp [← eq]
      exact mul_le_mul_of_nonneg_left (h k lt) lt.le
  have s : ∑ k, a k = 1-b := by simp [a,Finset.sum_sub_distrib,sum]
  have e : ∑ k, a k * f k = (∑ k, w k * f k) - b * f j := by
    simp [a,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have u := Finset.sum_le_sum (s := Finset.univ) (fun k _ => ha k)
  rw [← Finset.sum_mul,s,e] at u
  linarith

private theorem finiteFloor {I : Type} (x : I → ℝ) (is : List I) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ ∀ i ∈ is, 0 < x i → b ≤ x i := by
  induction is with
  | nil => exact ⟨1/2,by norm_num,le_rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨b,hb,b1,le⟩ := ih
    by_cases hi : 0 < x i
    · refine ⟨min b (x i),lt_min hb hi,(min_le_left _ _).trans b1,?_⟩
      intro j mem pos
      rcases List.mem_cons.mp mem with rfl | rest
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le j rest pos)
    · refine ⟨b,hb,b1,?_⟩
      intro j mem pos
      rcases List.mem_cons.mp mem with rfl | rest
      · exact (hi pos).elim
      · exact le j rest pos

omit [DecidableEq Q] in
private theorem posSerial {Y : Matrix Q Q ℝ} (hy : Rows Y) {l : Rel Q}
    (ey : ∀ i j, l i j ↔ 0 < Y i j) : Serial l := by
  intro i
  by_contra h
  have zero (j : Q) : Y i j = 0 := le_antisymm
    (le_of_not_gt fun p => h ⟨j,(ey i j).mpr p⟩) (hy.1 _ _)
  have e := hy.2 i
  simp [zero] at e

omit [DecidableEq Q] in
private theorem capP {Y : Matrix Q Q ℝ} (hy : Rows Y) (i j : Q) : Y i j ≤ 1 := by
  rw [← hy.2 i]
  exact Finset.single_le_sum (f := fun k => Y i k) (fun k _ => hy.1 i k) (Finset.mem_univ _)

omit [Fintype Q] [DecidableEq Q] in
private theorem recDown {l : Rel Q} (il : Idempotent l) {i j : Q}
    (hi : Recurrent l i) (ij : l i j) : Recurrent l j :=
  fun _ h => il.transitive (hi _ (il.transitive ij h)) ij

omit [Fintype Q] [DecidableEq Q] in
private theorem selfEdge {l : Rel Q} (il : Idempotent l) (tot : Serial l) {i : Q}
    (hi : Recurrent l i) : l i i := by
  obtain ⟨j,ij⟩ := tot i
  exact il.transitive ij (hi _ ij)

private theorem missingP {Y : Matrix Q Q ℝ} (hy : Rows Y) {l : Rel Q}
    (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j)
    (n : ℕ) {i j : Q} (bad : ¬ l i j) : (Y^(n+1)) i j = 0 := by
  induction n generalizing i with
  | zero =>
    rw [pow_one]
    exact le_antisymm (le_of_not_gt fun h => bad ((ey i j).mpr h)) (hy.1 _ _)
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases (hy.1 i k).eq_or_lt with z | h
    · rw [← z,zero_mul]
    rw [ih (i := k) (fun kj => bad (il.transitive ((ey i k).mpr h) kj)),mul_zero]

private theorem closedDiff {Y : Matrix Q Q ℝ} (hy : Rows Y) {l : Rel Q}
    (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j)
    {b : ℝ} (th : ∀ i j, l i j → b ≤ Y i j)
    {r : Q} (hr : Recurrent l r) (j : Q) (n : ℕ) :
    ∀ i k, l r i → l r k → (Y^n) i j - (Y^n) k j ≤ (1-b)^n := by
  classical
  have rr := selfEdge il (posSerial hy ey) hr
  induction n with
  | zero =>
    intro i k _ _
    rw [pow_zero,pow_zero,Matrix.one_apply,Matrix.one_apply]
    split <;> split <;> norm_num
  | succ n ih =>
    let B := Finset.univ.filter (fun i => l r i)
    have good (i) : i ∈ B ↔ l r i := by simp [B]
    let f := fun i => (Y^n) i j
    obtain ⟨a,ha,ma⟩ := Finset.exists_min_image B f ⟨r,(good r).mpr rr⟩
    have upper (i : Q) (hi : l r i) :
        (Y^(n+1)) i j ≤ (1-b)*(f a+(1-b)^n) + b*f r := by
      rw [pow_succ',Matrix.mul_apply]
      apply clipMean (Y i) f (hy.1 i) (hy.2 i) r ((ey i r).mp (hr _ hi)) (th _ _ (hr _ hi))
      intro k h
      have h' := ih k a (il.transitive hi ((ey i k).mpr h)) ((good a).mp ha)
      exact sub_le_iff_le_add'.mp h'
    have lower (i : Q) (hi : l r i) :
        (1-b)*(f a) + b*f r ≤ (Y^(n+1)) i j := by
      have u := clipMean (Y i) (fun k => -f k) (hy.1 i) (hy.2 i) r
        ((ey i r).mp (hr _ hi)) (th _ _ (hr _ hi)) (c := -f a)
        (fun k h => neg_le_neg (ma k ((good k).mpr (il.transitive hi ((ey i k).mpr h)))))
      simp only [mul_neg,Finset.sum_neg_distrib] at u
      rw [pow_succ',Matrix.mul_apply]
      change _ ≤ ∑ k, Y i k * f k
      linarith only [u]
    intro i k hi hk
    rw [pow_succ (1-b)]
    linarith only [upper i hi, lower k hk]

private theorem gapWithin {Y : Matrix Q Q ℝ} (hy : Rows Y) {l : Rel Q}
    (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j)
    {b : ℝ} (th : ∀ i j, l i j → b ≤ Y i j)
    {r : Q} (hr : Recurrent l r) (j : Q) (n m : ℕ) :
    |(Y^(m+n)) r j - (Y^n) r j| ≤ (1-b)^n := by
  have rr := selfEdge il (posSerial hy ey) hr
  have enabled (k : Q) (h : 0 < (Y^m) r k) : l r k := by
    cases m with
    | zero =>
      rw [pow_zero,Matrix.one_apply] at h
      split at h
      next eq => rwa [← eq]
      next => exact (lt_irrefl _ h).elim
    | succ m =>
      by_contra hx
      exact h.ne' (missingP hy il ey m hx)
  have pm := rowsPow hy m
  have sub : (Y^(m+n)) r j - (Y^n) r j =
      ∑ k, (Y^m) r k * ((Y^n) k j - (Y^n) r j) := by
    rw [pow_add,Matrix.mul_apply]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,pm.2,one_mul]
  rw [sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum : ∑ k, (Y^m) r k * (1-b)^n = (1-b)^n := by
    rw [← Finset.sum_mul,pm.2,one_mul]
  apply le_trans _ hsum.le
  refine Finset.sum_le_sum (fun k _ => ?_)
  rcases (pm.1 r k).eq_or_lt with z | pos
  · rw [← z,zero_mul,zero_mul,abs_zero]
  rw [abs_mul, abs_of_pos pos]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have cd := closedDiff hy il ey th hr j n
  exact abs_le.mpr ⟨by linarith only [cd r k rr (enabled k pos)],cd k r (enabled k pos) rr⟩

private theorem gapAll {Y : Matrix Q Q ℝ} (hy : Rows Y) {l : Rel Q}
    (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j)
    {b : ℝ} (hb : 0 < b) (b1 : b ≤ 1/2) (th : ∀ i j, l i j → b ≤ Y i j)
    (j : Q) (n m : ℕ) (i : Q) :
    |(Y^(m+n)) i j - (Y^n) i j| ≤ 2*(1-b/2)^n := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero,pow_zero (1-b/2)]
    have a := capP (rowsPow hy m) i j
    have c := capP (rowsPow hy 0) i j
    have e := (rowsPow hy m).1 i j
    have h := (rowsPow hy 0).1 i j
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | succ n ih =>
    obtain ⟨r,ir,hr⟩ := reach (posSerial hy ey) il.transitive Finset.univ.toList (by simp) i
    let f (k : Q) := (Y^(m+n)) k j - (Y^n) k j
    have eq : (Y^(m+n.succ)) i j - (Y^n.succ) i j = ∑ k, Y i k * f k := by
      rw [Nat.add_succ,pow_succ',pow_succ' Y n,Matrix.mul_apply,Matrix.mul_apply]
      simp only [f,mul_sub,Finset.sum_sub_distrib]
    rw [eq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have mul (k : Q) : |Y i k * f k| = Y i k * |f k| := by rw [abs_mul,abs_of_nonneg (hy.1 _ _)]
    simp only [mul]
    apply (clipMean (Y i) (fun k => |f k|) (hy.1 i) (hy.2 i) r
      ((ey _ _).mp ir) (th _ _ ir) (fun k _ => ih k)).trans
    have good : |f r| ≤ (1-b/2)^n :=
      (gapWithin hy il ey th hr j n m).trans
        (pow_le_pow_left₀ (by linarith : 0 ≤ 1-b) (by linarith : 1-b ≤ 1-b/2) n)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left good hb.le]

private theorem transient {Y : Matrix Q Q ℝ} (hy : Rows Y) {l : Rel Q}
    (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j)
    {b : ℝ} (th : ∀ i j, l i j → b ≤ Y i j)
    {j : Q} (tj : ¬ Recurrent l j) (n : ℕ) (i : Q) :
    (Y^(n+1)) i j ≤ (1-b)^n := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero]
    exact capP (rowsPow hy _) i j
  | succ n ih =>
    obtain ⟨r,ir,hr⟩ := reach (posSerial hy ey) il.transitive Finset.univ.toList (by simp) i
    have zero := missingP hy il ey n (i := r) (j := j) (fun rj => tj (recDown il hr rj))
    rw [pow_succ',Matrix.mul_apply]
    apply (clipMean (Y i) (fun k => (Y^(n+1)) k j) (hy.1 i) (hy.2 i) r
      ((ey _ _).mp ir) (th _ _ ir) (fun k _ => ih k)).trans
    rw [zero,pow_succ',mul_zero,add_zero]

private theorem persistent {Y : Matrix Q Q ℝ} (hy : Rows Y) {l : Rel Q}
    (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j)
    {b : ℝ} (hb : 0 < b) (b1 : b ≤ 1/2) (th : ∀ i j, l i j → b ≤ Y i j)
    {i j : Q} (hit : Sharp l i j) (n : ℕ) :
    b*b ≤ (Y^(n+1)) i j := by
  have inside (k : Q) (jk : l j k) (m : ℕ) : b ≤ (Y^(m+1)) k j := by
    induction m generalizing k with
    | zero => rw [pow_one]; exact th _ _ (hit.2 _ jk)
    | succ m ih =>
      rw [pow_succ',Matrix.mul_apply]
      have total : ∑ t, Y k t * b = b := by rw [← Finset.sum_mul,hy.2,one_mul]
      apply total.ge.trans
      apply Finset.sum_le_sum
      intro t _
      rcases (hy.1 k t).eq_or_lt with z | pos
      · simp [← z]
      exact mul_le_mul_of_nonneg_left
        (ih t (il.transitive jk ((ey _ _).mpr pos))) pos.le
  cases n with
  | zero =>
    rw [pow_one]
    exact (mul_le_of_le_one_right hb.le (by linarith : b ≤ 1)).trans (th _ _ hit.1)
  | succ n =>
    rw [pow_succ',Matrix.mul_apply]
    apply le_trans _ (Finset.single_le_sum (f := fun k => Y i k * (Y^(n+1)) k j)
      (fun k _ => mul_nonneg (hy.1 i k) ((rowsPow hy _).1 _ _)) (Finset.mem_univ j))
    exact mul_le_mul (th _ _ hit.1)
      (inside _ (selfEdge il (posSerial hy ey) hit.2) n) hb.le (hy.1 _ _)

private theorem realCauchy (f : ℕ → ℝ) {r : ℝ} (p : 0 < r) (q : r < 1)
    (uniform : ∀ n m : ℕ, |f (m+n) - f n| ≤ 2*r^n) :
    ∃ a, Tendsto f atTop (𝓝 a) ∧ ∀ n, |f n-a| ≤ 2*r^n := by
  have c : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have lim : Tendsto (fun n : ℕ => 2*r^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one p.le q).const_mul 2
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds he))
    refine ⟨N,?_⟩
    intro m hm n hn
    rw [Real.dist_eq]
    rcases le_total n m with h | h
    · have u := uniform n (m-n)
      rw [Nat.sub_add_cancel h] at u
      exact u.trans_lt (hN n hn)
    · have u := uniform m (n-m)
      rw [Nat.sub_add_cancel h,abs_sub_comm] at u
      exact u.trans_lt (hN m hm)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨a,ha,?_⟩
  intro n
  rw [abs_sub_comm]
  apply le_of_tendsto (((ha.comp (tendsto_add_atTop_nat n)).sub tendsto_const_nhds).abs)
  exact Eventually.of_forall (uniform n)

/-- Power convergence and exactly the sharp support, with no periodicity
assumption beyond idempotence of the Boolean support. -/
theorem powerLimit [Nonempty Q] (Y : Matrix Q Q ℝ) (hy : Rows Y)
    (l : Rel Q) (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j) :
    ∃ (Z : Matrix Q Q ℝ) (C ρ : ℝ), Rows Z ∧
      (∀ i j, Sharp l i j ↔ 0 < Z i j) ∧
      0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ∀ i j, |(Y^(n+1)) i j - Z i j| ≤ C * ρ^n := by
  obtain ⟨b,hb,b1,small⟩ := finiteFloor
    (fun t : Q × Q => Y t.1 t.2) Finset.univ.toList
  have th (i j : Q) (h : l i j) : b ≤ Y i j := small (i,j) (by simp) ((ey i j).mp h)
  let ρ := 1-b/2
  have p : 0 < ρ := by unfold ρ; linarith
  have q : ρ < 1 := by unfold ρ; linarith
  have single (i j : Q) : ∃ a : ℝ, Tendsto (fun n : ℕ => (Y^n) i j) atTop (𝓝 a) ∧
      ∀ n : ℕ, |(Y^n) i j - a| ≤ 2*ρ^n :=
    realCauchy _ p q (fun n m => gapAll hy il ey hb b1 th j n m i)
  choose f conv close using single
  let Z := Matrix.of f
  have limit (i j : Q) : Tendsto (fun n : ℕ => (Y^(n+1)) i j) atTop (𝓝 (Z i j)) :=
    (conv i j).comp (tendsto_add_atTop_nat 1)
  refine ⟨Z,2,ρ,⟨?_,?_⟩,?_,by norm_num,p,q,?_⟩
  · exact fun i j => ge_of_tendsto (limit i j)
      (Eventually.of_forall (fun n => (rowsPow hy (n+1)).1 i j))
  · intro i
    have c : Tendsto (fun n : ℕ => ∑ j, (Y^(n+1)) i j) atTop (𝓝 (∑ j, Z i j)) :=
      tendsto_finsetSum _ (fun j _ => limit i j)
    have unit (n : ℕ) : ∑ j, (Y^(n+1)) i j = 1 := (rowsPow hy _).2 i
    simp only [unit] at c
    exact tendsto_nhds_unique c tendsto_const_nhds
  · intro i j
    constructor
    · intro hit
      exact (mul_pos hb hb).trans_le (ge_of_tendsto (limit i j)
        (Eventually.of_forall (persistent hy il ey hb b1 th hit)))
    · intro positive
      constructor
      · by_contra bad
        apply positive.not_ge
        exact le_of_tendsto (limit i j)
          (Eventually.of_forall fun n => (missingP hy il ey n bad).le)
      · by_contra bad
        apply positive.not_ge
        have dec := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-b)
          (by linarith : 1-b < 1)
        exact le_of_tendsto_of_tendsto (limit i j) dec
          (Eventually.of_forall fun n => transient hy il ey th bad n i)
  · intro n i j
    apply (close i j (n+1)).trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg p.le n) q.le)
      (by norm_num)


end
end LT.Paths

namespace LT.QSpec
open Polynomial Matrix

noncomputable section
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

private def cut (M : Matrix Q Q ℝ) (D : Finset Q) : Matrix Q Q ℝ :=
  Matrix.of (fun i j => if i ∈ D then 0 else M i j)

omit [Fintype Q] [Nonempty Q] in
private theorem cut_add (M : Matrix Q Q ℝ) (i : Q) (D : Finset Q) :
    cut M (insert i D) = cut (M.updateRow i 0) D := by
  ext x y : 1
  by_cases e : x = i
  · subst x
    simp [cut]
  · simp [cut,e]

private def witness (s : Finset Q) (M : Matrix Q Q ℝ) (k : ℕ) : Prop :=
  ∃ D : Finset Q, D ⊆ s ∧ D.card = k ∧ 0 < (1 - cut M D).det

omit [Nonempty Q] in
private theorem witness_add (s : Finset Q) (M : Matrix Q Q ℝ) (i : Q) (hi : i ∉ s)
    (k : ℕ) : witness (insert i s) M k ↔
      witness s M k ∨ ∃ j, k = j+1 ∧ witness s (M.updateRow i 0) j := by
  constructor
  · rintro ⟨D,sub,hk,pos⟩
    by_cases mem : i ∈ D
    · refine Or.inr ⟨(D.erase i).card,?_,D.erase i,?_,rfl,?_⟩
      · exact hk.symm.trans (Finset.card_erase_add_one mem).symm
      · intro x hx
        obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (sub hx)).resolve_left ne
      · rw [←cut_add,Finset.insert_erase mem]
        exact pos
    · refine Or.inl ⟨D,?_,hk,pos⟩
      intro x hx
      rcases Finset.mem_insert.mp (sub hx) with rfl | h
      · contradiction
      · exact h
  · rintro (⟨D,sub,hk,pos⟩|⟨j,rfl,D,sub,rfl,pos⟩)
    · exact ⟨D,sub.trans (Finset.subset_insert _ _),hk,pos⟩
    · exact ⟨insert i D,Finset.insert_subset_insert i sub,
        Finset.card_insert_of_notMem (fun h => hi (sub h)),by rw [cut_add]; exact pos⟩

private theorem tilt_witness (s : Finset Q) (M : Matrix Q Q ℝ) (h : SubRows M) (k : ℕ) :
    0 < ((tilt s M).det).coeff k ↔ witness s M k := by
  induction s using Finset.induction_on generalizing M k with
  | empty =>
    have e : tilt ∅ M = Polynomial.C.mapMatrix (1-M) := by
      ext i j : 1
      simp [tilt]
    have z : cut M ∅ = M := by ext i j : 1; simp [cut]
    rw [e,←RingHom.map_det,coeff_C]
    constructor
    · intro hk
      split at hk
      · exact ⟨∅,Finset.Subset.refl _, by simp_all, by rw [z]; exact hk⟩
      · exact False.elim (lt_irrefl _ hk)
    · rintro ⟨D,sub,hk,pos⟩
      have eq : D = ∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
      subst D
      rw [z] at pos
      subst k
      simpa using pos
  | insert i s hi ih =>
    have sub : SubRows (M.updateRow i 0) := by
      constructor
      · intro a b
        by_cases eq : a = i
        · simp [eq]
        · rw [Matrix.updateRow_ne eq]; exact h.1 a b
      · intro a
        by_cases eq : a = i
        · simp [eq]
        · simp only [Matrix.updateRow_ne eq]
          exact h.2 a
    rw [witness_add s M i hi,tilt_insert s M i hi,coeff_add]
    cases k with
    | zero => simp [ih M h 0]
    | succ k =>
      rw [coeff_X_mul]
      simp only [Nat.succ.injEq,← ih M h,← ih _ sub]
      have a := tilt_nn s M h (k+1)
      have b := tilt_nn s (M.updateRow i 0) sub k
      constructor
      · intro sum
        by_cases pos : 0 < ((tilt s M).det).coeff (k+1)
        · exact Or.inl pos
        · exact Or.inr ⟨k,rfl,by linarith only [sum,pos]⟩
      · rintro (pos|⟨j,rfl,pos⟩) <;> linarith only [a,b,pos]

private theorem shifted_witness (M : Matrix Q Q ℝ) (h : SubRows M) (k : ℕ) :
    0 < (shifted M).coeff k ↔
      ∃ D : Finset Q, D.card = k ∧ 0 < (1 - cut M D).det := by
  rw [shifted_eq,tilt_witness _ _ h]
  simp [witness]

private def Hits (M : Matrix Q Q ℝ) (D : Finset Q) : Prop :=
  ∀ i, ∃ j ∈ D, 0 < M i j

private theorem pos_of_hits (M : Matrix Q Q ℝ) (hm : SubRows M)
    (D : Finset Q) (hD : Hits M D) : 0 < (1 - cut M D).det := by
  have sub : SubRows (cut M D) := by
    constructor
    · intro i j
      simp only [cut,Matrix.of_apply]
      split
      · exact le_rfl
      · exact hm.1 i j
    · intro i
      by_cases hi : i ∈ D
      · simp [cut,hi]
      · simpa [cut,hi] using hm.2 i
  apply lt_of_le_of_ne (detBound _ sub)
  intro h
  obtain ⟨v,vne,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h.symm
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  have ez (j : Q) (mem : j ∈ D) : v j = 0 := by
    have eq := congrFun hv j
    change v j = ∑ k, cut M D j k * v k at eq
    simpa only [cut,Matrix.of_apply,mem,ite_true,zero_mul,Finset.sum_const_zero] using eq
  obtain ⟨r,_,mx⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) Finset.univ_nonempty
  have pos : 0 < |v r| := by
    by_contra! notpos
    apply vne
    funext k
    exact abs_eq_zero.mp (le_antisymm ((mx k (Finset.mem_univ _)).trans notpos) (abs_nonneg _))
  have out : r ∉ D := fun mem => pos.ne (by rw [ez r mem,abs_zero])
  have eq := congrFun hv r
  change v r = ∑ k, cut M D r k * v k at eq
  simp only [cut,Matrix.of_apply,out,ite_false] at eq
  obtain ⟨j,mem,hit⟩ := hD r
  have drop : |v r| < |v r| := by
    conv => lhs; rw [eq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
    apply lt_of_lt_of_le _ (show ∑ k, M r k * |v r| ≤ |v r| by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left pos.le (hm.2 r))
    apply Finset.sum_lt_sum
    · intro k hk
      rw [abs_mul,abs_of_nonneg (hm.1 r k)]
      exact mul_le_mul_of_nonneg_left (mx k hk) (hm.1 r k)
    · refine ⟨j,Finset.mem_univ _,?_⟩
      rw [ez j mem,mul_zero,abs_zero]
      exact mul_pos hit pos
  exact lt_irrefl _ drop

omit [Nonempty Q] in
private theorem hits_of_pos (M : Matrix Q Q ℝ) (nn : ∀ i j, 0 ≤ M i j)
    (sum : ∀ i, ∑ j, M i j = 1)
    (tr : ∀ i j k, 0 < M i j → 0 < M j k → 0 < M i k)
    (D : Finset Q) (pos : 0 < (1 - cut M D).det) : Hits M D := by
  intro i
  by_contra! none
  let V := Finset.univ.filter (fun j => 0 < M i j)
  have ne : V.Nonempty := by
    by_contra hempty
    have z (j : Q) : M i j = 0 := by
      apply le_antisymm _ (nn i j)
      exact le_of_not_gt (fun hj => hempty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)
    have h := sum i
    simp [z] at h
  let x := (1-cut M D)⁻¹ *ᵥ (fun _ => (1:ℝ))
  have sol : (1-cut M D) *ᵥ x = (fun _ => (1:ℝ)) := by
    unfold x
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr pos.ne'),Matrix.one_mulVec]
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at sol
  obtain ⟨r,hr,mn⟩ := Finset.exists_min_image V x ne
  have edge := (Finset.mem_filter.mp hr).2
  have out : r ∉ D := fun mem => edge.not_ge (none r mem)
  have eq := congrFun sol r
  change x r - (∑ k, cut M D r k * x k) = 1 at eq
  simp only [cut,Matrix.of_apply,out,ite_false] at eq
  have b : x r ≤ ∑ k, M r k * x k := by
    have lower : (∑ k, M r k * x r) ≤ ∑ k, M r k * x k := by
      apply Finset.sum_le_sum
      intro k hk
      rcases (nn r k).eq_or_lt with z | p
      · rw [←z,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (mn k
          (Finset.mem_filter.mpr ⟨hk,tr i r k edge p⟩)) p.le
    rwa [←Finset.sum_mul,sum,one_mul] at lower
  linarith only [eq,b]

/-- Strict decrease of the first possible nonzero determinant degree.
A positive coefficient of Y always gives a positive predecessor in M. -/
theorem jump (M Y : Matrix Q Q ℝ) (hm : SubRows M)
    (yn : ∀ i j, 0 ≤ Y i j) (ys : ∀ i, ∑ j, Y i j = 1)
    (mt : ∀ i j k, 0 < M i j → 0 < M j k → 0 < M i k)
    (yt : ∀ i j k, 0 < Y i j → 0 < Y j k → 0 < Y i k)
    (sub : ∀ i j, 0 < Y i j → 0 < M i j)
    (r q : Q) (rr : ∀ j, 0 < Y r j → 0 < Y j r) (qq : ∀ j, 0 < Y q j → 0 < Y j q)
    (rq : 0 < M r q) (zero : Y r q = 0)
    (k : ℕ) (hk : 0 < (shifted Y).coeff k) :
    0 < k ∧ 0 < (shifted M).coeff (k-1) := by
  have hy : SubRows Y := ⟨yn,fun i => (ys i).le⟩
  obtain ⟨D,card,det⟩ := (shifted_witness Y hy k).mp hk
  have cover := hits_of_pos Y yn ys yt D det
  obtain ⟨a,ha,ra⟩ := cover r
  obtain ⟨b,hb,qb⟩ := cover q
  have ba : b ≠ a := by
    intro eq
    subst b
    have qr := yt q a r qb (rr a ra)
    exact (qq r qr).ne zero.symm
  refine ⟨by rw [←card]; exact Finset.card_pos.mpr ⟨a,ha⟩,
    (shifted_witness M hm _).mpr ⟨D.erase a,by rw [Finset.card_erase_of_mem ha,card],
      pos_of_hits M hm _ ?_⟩⟩
  intro i
  obtain ⟨j,hj,ij⟩ := cover i
  by_cases diff : j = a
  · subst j
    have ir := mt i a r (sub i a ij) (sub a r (rr a ra))
    exact ⟨b,Finset.mem_erase.mpr ⟨ba,hb⟩,mt i q b (mt i r q ir rq) (sub q b qb)⟩
  · exact ⟨j,Finset.mem_erase.mpr ⟨diff,hj⟩,sub i j ij⟩

end
end LT.QSpec

namespace LT.Paths
open LT.QSpec
noncomputable section
variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  {P : A → Matrix Q Q ℝ} {X Y Z : Matrix Q Q ℝ} {h : ℕ}

omit [Nonempty Q] [DecidableEq Q] in
theorem mult (a : Rows X) (b : Rows Y) : Rows (X*Y) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (a.1 i k) (b.1 k j))
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,b.2,mul_one,a.2]

omit [Nonempty Q] in
theorem word (ok : ∀ a, Rows (P a)) (w : List A) : Rows (w.map P).prod := by
  induction w with
  | nil =>
    rw [List.map_nil,List.prod_nil]
    constructor
    · intro i j
      rw [Matrix.one_apply]; split <;> norm_num
    · intro i; simp [Matrix.one_apply]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons]
    exact mult (ok a) ih

def Near (X Y : Matrix Q Q ℝ) (t : ℝ) := ∀ i j, |X i j - Y i j| ≤ t

omit [Nonempty Q] [DecidableEq Q] in
theorem cap (a : Rows X) (i j : Q) : X i j ≤ 1 := by
  rw [← a.2 i]
  exact Finset.single_le_sum (f := X i) (fun k _ => a.1 i k) (Finset.mem_univ j)

omit [Nonempty Q] [DecidableEq Q] in
theorem sumNear {t : ℝ} (e : Near X Y t) (i : Q) :
    ∑ j, |X i j - Y i j| ≤ Fintype.card Q * t := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => e i j))

omit [Nonempty Q] [DecidableEq Q] in
theorem multNear {X' Y' : Matrix Q Q ℝ} {s t : ℝ} (a : Rows X) (b : Rows Y')
    (e : Near X X' s) (f : Near Y Y' t) : Near (X*Y) (X'*Y') (s * Fintype.card Q + t) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have each (k : Q) : |X i k*Y k j-X' i k*Y' k j| ≤ s + X i k*t := by
    rw [show X i k*Y k j-X' i k*Y' k j =
      (X i k-X' i k)*Y' k j + X i k*(Y k j-Y' k j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (a.1 i k),abs_of_nonneg (b.1 k j)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (cap b k j)).trans (e i k))
      (mul_le_mul_of_nonneg_left (f k j) (a.1 i k))
  apply (Finset.sum_le_sum (fun k _ => each k)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,a.2,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_comm s]

/-- A fixed word family approximating X at arbitrary exponential accuracy. -/
def Fast (P : A → Matrix Q Q ℝ) (h : ℕ) (X : Matrix Q Q ℝ) : Prop :=
  Rows X ∧ ∀ t : ℝ, 0 < t → ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∃ w : List A, w.length ≤ C*n^h ∧ Near (w.map P).prod X (t^n)

/-- Include a parameter k that can grow at most linearly with the precision index. -/
def Sweep (P : A → Matrix Q Q ℝ) (h : ℕ) (M : ℕ → Matrix Q Q ℝ) : Prop :=
  (∀ k, Rows (M k)) ∧ ∀ L : ℕ, ∀ t : ℝ, 0 < t → ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∀ k : ℕ, k ≤ L*n → ∃ w : List A, w.length ≤ C*n^h ∧ Near (w.map P).prod (M k) (t^n)

theorem factor (t : ℝ) (ht : 0 < t) (B : ℝ) (hb : 0 < B) :
    ∃ u : ℝ, 0 < u ∧ ∀ n : ℕ, 0 < n → B*n*u^n ≤ t^n := by
  let D := 2*(B+1)
  have dp : 0 < D := by unfold D; positivity
  refine ⟨t/D,div_pos ht dp,?_⟩
  intro n hn
  have n2 : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have bn : B ≤ (B+1)^n := (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith) hn.ne')
  have big : B*n ≤ D^n := by
    unfold D
    rw [mul_pow,mul_comm (2^n)]
    exact mul_le_mul bn n2 (by positivity) (by positivity)
  rw [div_pow,← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left big (by positivity))

omit [Nonempty Q] in
theorem constWord (ok : ∀ a, Rows (P a)) (w : List A) (h : ℕ) :
    Fast P h (w.map P).prod := by
  refine ⟨word ok w, fun t ht => ⟨w.length,fun n hn => ⟨w,?_,?_⟩⟩⟩
  · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
  · intro i j; simp; positivity

omit [Nonempty Q] in
theorem constSweep (f : Fast P h X) : Sweep P h (fun _ => X) := by
  refine ⟨fun _ => f.1,?_⟩
  intro _ t ht
  obtain ⟨C,c⟩ := f.2 t ht
  exact ⟨C,fun n hn _ _ => c n hn⟩

omit [Nonempty Q] in
theorem mulSweep {F G : ℕ → Matrix Q Q ℝ} (ok : ∀ a, Rows (P a))
    (f : Sweep P h F) (g : Sweep P h G) : Sweep P h (fun k => F k * G k) := by
  refine ⟨fun k => mult (f.1 k) (g.1 k),?_⟩
  intro L t ht
  obtain ⟨u,hu,sh⟩ := factor t ht ((Fintype.card Q:ℝ)+1) (by positivity)
  obtain ⟨C,c⟩ := f.2 L u hu
  obtain ⟨D,d⟩ := g.2 L u hu
  refine ⟨C+D,?_⟩
  intro n hn k hk
  obtain ⟨x,xl,xa⟩ := c n hn k hk
  obtain ⟨y,yl,ya⟩ := d n hn k hk
  refine ⟨x++y,by rw [List.length_append,add_mul]; exact Nat.add_le_add xl yl,?_⟩
  rw [List.map_append,List.prod_append]
  intro i j
  apply (multNear (word ok x) (g.1 k) xa ya i j).trans
  apply le_trans _ (sh n hn)
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_comm (u^n),← add_one_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) nn) (by positivity)

omit [Nonempty Q] in
theorem mulFast (ok : ∀ a, Rows (P a)) (f : Fast P h X) (g : Fast P h Y) :
    Fast P h (X*Y) := by
  have sweep := mulSweep ok (constSweep f) (constSweep g)
  refine ⟨sweep.1 0,?_⟩
  intro t ht
  obtain ⟨C,c⟩ := sweep.2 0 t ht
  exact ⟨C,fun n hn => c n hn 0 (by omega)⟩

omit [Nonempty Q] in
theorem fastUp {k : ℕ} (f : Fast P h X) (hk : h ≤ k) : Fast P k X := by
  refine ⟨f.1,?_⟩
  intro t ht
  obtain ⟨C,c⟩ := f.2 t ht
  refine ⟨C,?_⟩
  intro n hn
  obtain ⟨w,len,near⟩ := c n hn
  exact ⟨w,len.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hk)),near⟩

omit [Nonempty Q] in
theorem powerSweep (ok : ∀ a, Rows (P a)) (f : Fast P h X) :
    Sweep P (h+1) (fun k => X^(k+1)) := by
  refine ⟨fun k => rowsPow f.1 _,?_⟩
  intro L t ht
  obtain ⟨u,hu,sh⟩ := factor t ht (((L:ℝ)+1)*((Fintype.card Q:ℝ)+1)) (by positivity)
  obtain ⟨C,c⟩ := f.2 u hu
  refine ⟨(L+1)*C,?_⟩
  intro n hn k hk
  obtain ⟨x,xl,xa⟩ := c n hn
  let w := (List.replicate (k+1) x).flatten
  have len (m : ℕ) : (List.replicate m x).flatten.length = m*x.length := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  have pr (m : ℕ) : ((List.replicate m x).flatten.map P).prod = (x.map P).prod ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ,List.flatten_cons,List.map_append,List.prod_append,ih,pow_succ']
  have kn : k+1 ≤ (L+1)*n := by rw [add_mul,one_mul]; omega
  refine ⟨w,?_,?_⟩
  · unfold w
    rw [len]
    apply (Nat.mul_le_mul kn xl).trans
    rw [pow_succ]; exact le_of_eq (by ring)
  · unfold w
    rw [pr]
    intro i j
    apply (perturb (word ok x) f.1 _ (sumNear xa) _ i j).trans
    have a : ((k+1:ℕ):ℝ) ≤ ((L:ℝ)+1)*n := by exact_mod_cast kn
    apply le_trans _ (sh n hn)
    calc
      _ ≤ (((L:ℝ)+1)*n)*(((Fintype.card Q:ℝ)+1)*u^n) := by
        exact mul_le_mul a (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring

end
end LT.Paths

namespace LT.Paths
open LT.QSpec
noncomputable section
variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  {P : A → Matrix Q Q ℝ} {X Y Z : Matrix Q Q ℝ} {h : ℕ}

def Exp (M : ℕ → Matrix Q Q ℝ) (Y : Matrix Q Q ℝ) :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n, Near (M n) Y (C*ρ^n)

omit [Nonempty Q] in
theorem fastLimit {M : ℕ → Matrix Q Q ℝ} (f : Sweep P h M)
    (hy : Rows Y) (e : Exp M Y) : Fast P h Y := by
  obtain ⟨C,ρ,cp,rp,r1,err⟩ := e
  refine ⟨hy,?_⟩
  intro t ht
  obtain ⟨u,hu,sh⟩ := factor t ht (1+C) (by positivity)
  obtain ⟨L,low⟩ := exists_pow_lt_of_lt_one hu r1
  obtain ⟨B,c⟩ := f.2 L u hu
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨w,len,a⟩ := c n hn (L*n) le_rfl
  refine ⟨w,len,?_⟩
  intro i j
  apply (abs_sub_le _ (M (L*n) i j) _).trans
  apply (add_le_add (a i j) (err _ i j)).trans
  have small : ρ^(L*n) ≤ u^n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) low.le _
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ u^n+C*u^n := add_le_add le_rfl (mul_le_mul_of_nonneg_left small cp.le)
    _ = (1+C)*u^n := by ring
    _ ≤ (1+C)*n*u^n := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) nn) (by positivity)
    _ ≤ _ := sh _ hn

omit [Nonempty Q] [DecidableEq Q] in
theorem comparable (hx : Rows X) (hy : Rows Y)
    (same : ∀ i j, 0 < X i j ↔ 0 < Y i j) :
    ∃ E : ℝ, 1 < E ∧ (∀ i j, X i j ≤ E * Y i j) ∧ ∀ i j, Y i j ≤ E * X i j := by
  obtain ⟨D,bd⟩ := Finite.exists_le (fun p : Q × Q => max (X p.1 p.2 / Y p.1 p.2)
    (Y p.1 p.2 / X p.1 p.2))
  let E := max 2 D
  have help (i j : Q) : X i j ≤ E * Y i j ∧ Y i j ≤ E * X i j := by
    by_cases h : 0 < X i j
    · have b : max (X i j / Y i j) (Y i j / X i j) ≤ E := (bd (i,j)).trans (le_max_right _ _)
      exact ⟨(div_le_iff₀ ((same i j).mp h)).mp ((le_max_left _ _).trans b),
        (div_le_iff₀ h).mp ((le_max_right _ _).trans b)⟩
    · have zx := le_antisymm (le_of_not_gt h) (hx.1 i j)
      have zy := le_antisymm (le_of_not_gt (mt (same i j).mpr h)) (hy.1 i j)
      simp only [zx,zy,mul_zero,le_refl,and_self]
  exact ⟨E,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),fun i j => (help i j).1,
    fun i j => (help i j).2⟩

omit [Nonempty Q] [DecidableEq Q] in
theorem liftCmp {E : ℝ} {L R : Matrix Q Q ℝ} (a : Rows L) (b : Rows R)
    (cmp : ∀ i j, X i j ≤ E*Y i j) : ∀ i j, (L*X*R) i j ≤ E*(L*Y*R) i j := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (b.1 k j)
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_le_sum (fun u _ => ?_)
  rw [mul_left_comm E]
  exact mul_le_mul_of_nonneg_left (cmp u k) (a.1 i u)

omit [Nonempty Q] [DecidableEq Q] in
theorem liftExp {M : ℕ → Matrix Q Q ℝ} {L R : Matrix Q Q ℝ}
    (a : Rows L) (b : Rows R) (y : Rows Y) (m : ∀ j, Rows (M j))
    (e : Exp M Y) : Exp (fun j => L * M j * R) (L * Y * R) := by
  obtain ⟨C,ρ,cp,rp,r1,err⟩ := e
  refine ⟨C*(Fintype.card Q+1),ρ,by positivity,rp,r1,?_⟩
  intro n i j
  have z : Near L L 0 := by intro x y; simp
  have r : Near R R 0 := by intro x y; simp
  have u := multNear (mult a (m n)) b (multNear a y z (err n)) r i j
  apply u.trans
  simp only [zero_mul,zero_add,add_zero]
  nlinarith only [show 0 ≤ C*ρ^n by positivity]

def Edge (P : A → Matrix Q Q ℝ) (h : ℕ) (X Y : Matrix Q Q ℝ) : Prop :=
  ∃ M : ℕ → Matrix Q Q ℝ, M 0 = X ∧ Sweep P h M ∧ Rows Y ∧ Exp M Y ∧
    ∃ E : ℝ, 1 < E ∧ (∀ j a b, M (j+1) a b ≤ E * M j a b) ∧
    (∀ j a b, M j a b ≤ E * M (j+1) a b)

omit [Nonempty Q] in
theorem edge {L R : Matrix Q Q ℝ} (ok : ∀ a, Rows (P a)) (a : Fast P h L) (b : Fast P h R)
    (f : Sweep P h (fun k => X^(k+1))) (x : Rows X) (y : Rows Y)
    (e : Exp (fun k => X^(k+1)) Y) (same : ∀ i j, 0 < (X*X) i j ↔ 0 < X i j) :
    Edge P h (L*X*R) (L*Y*R) := by
  obtain ⟨E,ep,u,v⟩ := comparable (mult x x) x same
  have oneRow : Rows (1 : Matrix Q Q ℝ) := by simpa using rowsPow x 0
  refine ⟨fun j => L * X^(j+1) * R, by simp,
    mulSweep ok (mulSweep ok (constSweep a) f) (constSweep b),
    mult (mult a.1 y) b.1,liftExp a.1 b.1 y f.1 e,E,ep,?_,?_⟩
  · intro n
    apply liftCmp a.1 b.1
    have z := liftCmp (rowsPow x n) oneRow u
    simpa only [mul_one, ← mul_assoc, ← pow_succ] using z
  · intro n
    apply liftCmp a.1 b.1
    have z := liftCmp (rowsPow x n) oneRow v
    simpa only [mul_one, ← mul_assoc, ← pow_succ] using z

end
end LT.Paths

namespace LT.Paths
open QSpec Graph Lower
noncomputable section
variable {A Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]
  {P : A → Matrix Q Q ℝ} {X Y Z : Matrix Q Q ℝ} {h : ℕ}

def Supports (X : Matrix Q Q ℝ) (l : Rel Q) := ∀ i j, l i j ↔ 0 < X i j

omit [Nonempty Q] [DecidableEq Q] in
theorem supportsMul {l r : Rel Q} (x : Rows X) (y : Rows Y) (a : Supports X l)
    (b : Supports Y r) : Supports (X*Y) (Lower.comp l r) := by
  intro i j
  rw [Matrix.mul_apply]
  constructor
  · rintro ⟨k,u,v⟩
    exact (mul_pos ((a i k).mp u) ((b k j).mp v)).trans_le
      (Finset.single_le_sum (f := fun t => X i t * Y t j)
      (fun t _ => mul_nonneg (x.1 i t) (y.1 t j)) (Finset.mem_univ _))
  · intro hp
    by_contra hn
    apply hp.not_ge
    apply Finset.sum_nonpos
    intro k _
    by_cases u : 0 < X i k
    · have v : ¬0 < Y k j := fun v => hn ⟨k,(a i k).mpr u,(b k j).mpr v⟩
      exact mul_nonpos_of_nonneg_of_nonpos u.le (le_of_not_gt v)
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt u) (y.1 k j)

omit [Nonempty Q] in
theorem topPos (X : Matrix Q Q ℝ) : 0 < (shifted X).coeff (Fintype.card Q) := by
  unfold shifted
  rw [← Matrix.charpoly_natDegree_eq_dim (X - 1)]
  rw [(X-1).charpoly_monic.coeff_natDegree]
  exact zero_lt_one

def ord (X : Matrix Q Q ℝ) : ℕ := by
  classical
  exact Nat.find (show ∃ n, 0 < (shifted X).coeff n from ⟨_,topPos X⟩)

omit [Nonempty Q] in
theorem ordPos (X : Matrix Q Q ℝ) : 0 < (shifted X).coeff (ord X) := by
  classical
  exact Nat.find_spec (show ∃ n, 0 < (shifted X).coeff n from ⟨_,topPos X⟩)

omit [Nonempty Q] in
theorem ordMin {n : ℕ} (a : 0 < (shifted X).coeff n) : ord X ≤ n := by
  classical
  exact Nat.find_min' (show ∃ n, 0 < (shifted X).coeff n from ⟨_,topPos X⟩) a

theorem ordZero (x : Rows X) {n : ℕ} (h : n < ord X) : (shifted X).coeff n = 0 := by
  have z := shifted_nn X ⟨x.1,fun i => (x.2 i).le⟩ n
  exact le_antisymm (le_of_not_gt (fun b => h.not_ge (ordMin b))) z

/-- A transition node whose minimum nonzero degree strictly rises. -/
def Rise (P : A → Matrix Q Q ℝ) (h : ℕ) : Prop :=
  ∃ X Y, Edge P h X Y ∧ ord X < ord Y

/-- The two endpoints may be multiplied by arbitrary fast contexts.
If the order increases, at least one elementary stabilization accounts for it. -/
def Route (P : A → Matrix Q Q ℝ) (h : ℕ) (X Y : Matrix Q Q ℝ) : Prop :=
  ∀ H, h ≤ H → ∀ L R, Fast P H L → Fast P H R →
    ord (L * X * R) < ord (L * Y * R) → Rise P H

def Trace (P : A → Matrix Q Q ℝ) (h : ℕ) (l e : Rel Q) : Prop :=
  ∃ X Y, Supports X e ∧ Supports Y l ∧ Fast P h X ∧ Fast P h Y ∧ Route P h X Y

omit [Nonempty Q] in
theorem traceMul {l e r g : Rel Q} {k : ℕ} (ok : ∀ a, Rows (P a))
    (a : Trace P h l e) (b : Trace P k r g) :
    Trace P (max h k) (Lower.comp l r) (Lower.comp e g) := by
  obtain ⟨U,V,ue,vl,fu,fv,uv⟩ := a
  obtain ⟨S,T,sg,tr,fs,ft,st⟩ := b
  refine ⟨U*S,V*T,supportsMul fu.1 fs.1 ue sg,supportsMul fv.1 ft.1 vl tr,
    mulFast ok (fastUp fu (le_max_left _ _)) (fastUp fs (le_max_right _ _)),
    mulFast ok (fastUp fv (le_max_left _ _)) (fastUp ft (le_max_right _ _)),?_⟩
  intro H hH L R left right up
  have hh := le_of_max_le_left hH
  have kh := le_of_max_le_right hH
  rcases lt_or_ge (ord (L*(U*S)*R)) (ord (L*(V*S)*R)) with first | rest
  · apply uv H hh L (S*R) left (mulFast ok (fastUp fs kh) right)
    simpa only [mul_assoc] using first
  · apply st H kh (L*V) R (mulFast ok left (fastUp fv hh)) right
    simpa only [mul_assoc] using rest.trans_lt up

omit [Nonempty Q] in
theorem sweepUp {M : ℕ → Matrix Q Q ℝ} {k : ℕ} (f : Sweep P h M) (hk : h ≤ k) :
    Sweep P k M := by
  refine ⟨f.1,?_⟩
  intro L t ht
  obtain ⟨C,c⟩ := f.2 L t ht
  refine ⟨C,?_⟩
  intro n hn j hj
  obtain ⟨w,len,near⟩ := c n hn j hj
  exact ⟨w,len.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hk)),near⟩

theorem traceSharp {l e : Rel Q} (ok : ∀ a, Rows (P a)) (a : Trace P h l e)
    (il : Idempotent l) : Trace P (h+1) (Sharp l) e := by
  obtain ⟨X,Y,xe,yl,fx,fy,route⟩ := a
  obtain ⟨Z,C,ρ,rz,zs,cp,rp,r1,err⟩ := powerLimit Y fy.1 l il yl
  have lim : Exp (fun k => Y^(k+1)) Z := ⟨C,ρ,cp,rp,r1,err⟩
  have sw := powerSweep ok fy
  refine ⟨X,Z,xe,zs,fastUp fx (Nat.le_succ _),fastLimit sw rz lim,?_⟩
  intro H hH L R left right up
  rcases lt_or_ge (ord (L*X*R)) (ord (L*Y*R)) with first | rest
  · exact route H (by omega) L R left right first
  · have same (i j : Q) : 0 < (Y*Y) i j ↔ 0 < Y i j :=
      ((supportsMul fy.1 fy.1 yl yl i j).symm.trans (il i j).symm).trans (yl i j)
    exact ⟨_,_,edge ok left right (sweepUp sw hH) fy.1 rz lim same,rest.trans_lt up⟩

end
end LT.Paths

namespace LT.Paths
open LT.QSpec LT.Quant LT.Input
noncomputable section

variable {A Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

omit [Nonempty Q] in
theorem realWordProd (P : A → Matrix Q Q ℝ) (w : List A) :
    realWord P w = (w.map (fun a => (P a).map (RingHom.id ℝ))).prod := by
  induction w with
  | nil =>
    ext i j
    simp [realWord,table, Matrix.one_apply]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    ext i j
    rw [Matrix.mul_apply]
    change (RingHom.id ℝ) ((List.map P (a::w)).prod i j) = _
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply,map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul]
    rfl

/-- Uniformly choose the exponential precision before requesting a word from a sweep. -/
theorem precision (K : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ ∀ N T : ℕ, T ≤ K*N →
      (T:ℝ) * (d * t^(Nat.log 2 N + 1)) ≤ 1/(128*d) := by
  let B := 128*d*d*((K:ℝ)+1)
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨t,tp,rate⟩ := factor (1/2) (by norm_num) B bp
  refine ⟨t,tp,?_⟩
  intro N T tn
  let n := Nat.log 2 N + 1
  have np : 0 < n := by unfold n; omega
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  have lg : (N:ℝ) ≤ 2^n := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have small : B*t^n ≤ (1/2:ℝ)^n :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right bp.le n1) (by positivity)).trans
      (rate n np)
  rw [div_pow,one_pow] at small
  have total : B*t^n*N ≤ 1 :=
    (mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ B*t^n)).trans
      ((le_div_iff₀ (by positivity)).mp small)
  have ts : (T:ℝ) ≤ ((K:ℝ)+1)*N :=
    (show (T:ℝ) ≤ (K:ℝ)*N by exact_mod_cast tn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (((K:ℝ)+1)*N) * (d*t^n) * (128*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ts (by positivity)) (by positivity)
    _ = B*t^n*N := by unfold B; ring
    _ ≤ 1 := total

/-- A drop of the first nonzero coefficient along an edge supplies actual
finite words at every sufficiently large scale. -/
theorem link (P : A → Matrix Q Q ℝ) (sto : LT.Input.Stochastic P)
    {h : ℕ} {X Y : Matrix Q Q ℝ}
    (edge : Edge (fun a => (P a).map (RingHom.id ℝ)) h X Y)
    (m : ℕ) (hm : m < Fintype.card Q)
    (vanish : ∀ k < m, (shifted X).coeff k = 0)
    (positive : 0 < (shifted X).coeff m) (drop : (shifted Y).coeff m = 0)
    {ε : ℝ} (tiny : ε ≤ 1 / (256 * (Fintype.card Q : ℝ)^2)) :
    ∃ C N₀ : ℕ, 0 < C ∧ LT.Quant.Levels (LT.Input.table P) ε h C N₀ := by
  obtain ⟨M,base,sweep,hy,exp,E,ep,upper,lower⟩ := edge
  subst X
  obtain ⟨K,N₀,pick⟩ := logScale M Y sweep.1 hy m hm vanish positive drop E ep upper lower exp
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨t,tp,budget⟩ := precision K (Fintype.card Q) hd
  obtain ⟨C,sw⟩ := sweep.2 K t tp
  refine ⟨K+C+1,N₀+1,by omega,?_⟩
  intro N hn
  obtain ⟨j,T,z,v,jl,nt,tn,hv,eig,lo,hi⟩ := pick N (by omega)
  obtain ⟨w,len,near⟩ := sw (Nat.log 2 N + 1) (by omega) j (by omega)
  rw [← realWordProd] at near
  refine ⟨w,T,nt,tn.trans (Nat.mul_le_mul_right N (by omega)),
    len.trans (Nat.mul_le_mul_right _ (by omega)),byEntries P w tiny ?_⟩
  intro a b hb far
  have hx : Rows (realWord P w) := by
    constructor
    · intro i k
      change (0:ℝ) ≤ (table P w i k : ℝ)
      exact_mod_cast (row P sto w i).1 k
    · intro i
      change ∑ k, (table P w i k : ℝ) = 1
      exact_mod_cast (row P sto w i).2
  have hT : 0 < T := by omega
  simpa only [castPower] using separateNear (realWord P w) (M j) hx (sweep.1 j) z v hv eig T lo hi
    (Fintype.card Q * t^(Nat.log 2 N + 1)) (by positivity) (sumNear near)
    (budget N T tn) a b hb far hT

end
end LT.Paths

namespace LT.Paths
open LT.Graph LT.Input LT.QSpec LT.Quant
noncomputable section

variable {A Q : Type} {p : Lower.Table A Q} {l e : Rel Q} {h : ℕ}

/-- Depth counts nested stabilizations only. Binary products cost no depth. -/
inductive Depth (p : Lower.Table A Q) : ℕ → Rel Q → Rel Q → Prop where
  | gen (w : List A) (hw : w.length ≤ 1) : Depth p 0 (Lower.supp p w) (Lower.supp p w)
  | mul {h k : ℕ} {l e r f : Rel Q} : Depth p h l e → Depth p k r f →
      Depth p (max h k) (Lower.comp l r) (Lower.comp e f)
  | stabilize {h : ℕ} {l e : Rel Q} : Depth p h l e → Idempotent l → Idempotent e →
      Depth p (h+1) (Sharp l) e

theorem Depth.generated (d : Depth p h l e) : Generated p l e := by
  induction d with
  | gen w h => exact .gen w h
  | mul _ _ i j => exact .mul i j
  | stabilize _ il ie i => exact .stabilize i il ie

theorem ofGenerated (g : Generated p l e) : ∃ h, Depth p h l e := by
  induction g with
  | gen w h => exact ⟨0,.gen w h⟩
  | mul _ _ i j =>
    obtain ⟨_,a⟩ := i
    obtain ⟨_,b⟩ := j
    exact ⟨_,.mul a b⟩
  | stabilize _ il ie i =>
    obtain ⟨_,a⟩ := i
    exact ⟨_,.stabilize a il ie⟩

variable [Fintype Q] [Nonempty Q] [DecidableEq Q] (P : A → Matrix Q Q ℝ)
abbrev realLetters (P : A → Matrix Q Q ℝ) := fun a => (P a).map (RingHom.id ℝ)

omit [Nonempty Q] [DecidableEq Q] in
theorem castRows (sto : Stochastic P) : ∀ a, Rows (realLetters P a) := by
  intro a
  constructor
  · intro i j
    change 0 ≤ (P a i j : ℝ)
    exact_mod_cast sto.1 a i j
  · intro i
    change ∑ j, (P a i j : ℝ) = 1
    exact_mod_cast sto.2 a i

theorem trace (sto : Stochastic P) (d : Depth (table P) h l e) :
    Trace (realLetters P) h l e := by
  have ok := castRows P sto
  induction d with
  | gen w _ =>
    have sup : Supports (w.map (realLetters P)).prod (Lower.supp (table P) w) := by
      rw [← realWordProd]
      intro i j
      change 0 < table P w i j ↔ 0 < (table P w i j : ℝ)
      simp
    have fast := constWord ok w 0
    exact ⟨_,_,sup,sup,fast,fast,fun _ _ _ _ _ _ lt => False.elim (lt_irrefl _ lt)⟩
  | mul _ _ a b => exact traceMul ok a b
  | stabilize _ il _ i => exact traceSharp ok i il

theorem riseOfLeak [Fintype A] (sto : Stochastic P) (d : Depth (table P) h l e)
    (il : Idempotent l) (ie : Idempotent e) (bad : ¬NoLeak l e) :
    Rise (realLetters P) h := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  obtain ⟨X,Y,xe,yl,fx,fy,route⟩ := trace P sto d
  have unit : Fast (realLetters P) h 1 := by simpa using constWord (castRows P sto) [] h
  apply route h le_rfl 1 1 unit unit
  simp only [one_mul,mul_one]
  unfold NoLeak at bad
  push Not at bad
  obtain ⟨r,q,hr,hq,rq,miss⟩ := bad
  have sub := (validGenerated s d.generated).2
  have z : Y r q = 0 :=
    le_antisymm (le_of_not_gt (fun u => miss ((yl r q).mpr u))) (fy.1.1 r q)
  obtain ⟨kp,prev⟩ := jump X Y ⟨fx.1.1, fun i => (fx.1.2 i).le⟩ fy.1.1 fy.1.2
    (fun i j k a b => (xe i k).mp ((ie i k).mpr ⟨j,(xe i j).mpr a,(xe j k).mpr b⟩))
    (fun i j k a b => (yl i k).mp ((il i k).mpr ⟨j,(yl i j).mpr a,(yl j k).mpr b⟩))
    (fun i j a => (xe i j).mp (sub i j ((yl i j).mpr a))) r q
    (fun j a => (yl j r).mp (hr j ((yl r j).mpr a)))
    (fun j a => (yl j q).mp (hq j ((yl q j).mpr a)))
    ((xe r q).mp rq) z (ord Y) (ordPos Y)
  have bound := ordMin prev
  omega

variable [Fintype A] {ε : ℝ}

theorem levelsOfDepth (sto : Stochastic P) (d : Depth (table P) h l e)
    (il : Idempotent l) (ie : Idempotent e) (bad : ¬NoLeak l e)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ C N₀ : ℕ, 0 < C ∧ Levels (table P) ε h C N₀ := by
  obtain ⟨X,Y,ed,lt⟩ := riseOfLeak P sto d il ie bad
  have rx : Rows X := by
    obtain ⟨M,u,sw,_⟩ := ed
    rw [← u]
    exact sw.1 0
  have ry : Rows Y := by
    obtain ⟨_,_,_,hy,_⟩ := ed
    exact hy
  exact link P sto ed (ord X) (lt.trans_le (ordMin (topPos Y)))
    (fun _ k => ordZero rx k) (ordPos X) (ordZero ry lt) tiny

theorem levelsOfLeak (sto : Stochastic P) (bad : ¬Sem.RealLeaktight (table P))
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ h C N₀ : ℕ, 0 < C ∧ Levels (table P) ε h C N₀ := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  have neg : ¬Leaktight (table P) := fun a => bad (Sem.semantic_iff_real.mp (Sem.toSemantic s a))
  obtain ⟨l,hl⟩ := not_forall.mp neg
  obtain ⟨e,he⟩ := not_forall.mp hl
  obtain ⟨g,he⟩ := not_imp.mp he
  obtain ⟨il,he⟩ := not_imp.mp he
  obtain ⟨ie,fail⟩ := not_imp.mp he
  obtain ⟨h,d⟩ := ofGenerated g
  exact ⟨h,levelsOfDepth P sto d il ie fail tiny⟩

/-- A single family of constants works across horizons, confidence levels
and finite tester and tape spaces. β=0 includes all deterministic testers. -/
theorem probeBounds (sto : Stochastic P) (bad : ¬Sem.RealLeaktight (table P))
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ h C N₀ : ℕ, 0 < C ∧
    ∀ {S Ω : Type} [Fintype Ω] [Fintype S] (M : Tester A Q S Ω) (H B : ℕ),
      Fintype.card S ≤ 2^B →
      (Reliable (table P) ε 0 H M →
        Nat.log 2 (H / (C*C*(Nat.log 2 H+1)^h)) ≤ B+2+Nat.log 2 N₀) ∧
      ∀ (β : ℝ) (R : ℕ), Reliable (table P) ε β H M → 0 ≤ β →
        2^R * (Fintype.card Q : ℝ)^2 * β < 1 →
        Nat.log 2 (min (H / (C*C*(Nat.log 2 H+1)^h)) (R/C)) ≤ B+2+Nat.log 2 N₀ := by
  obtain ⟨h,C,N₀,cp,fam⟩ := levelsOfLeak P sto bad tiny
  refine ⟨h,C,N₀,cp,?_⟩
  intro S Ω _ _ M H B bits
  exact ⟨fun ok => exactBound fam cp M ok B bits,
    fun β R ok bn bu => minBound fam cp M ok R bn bu B bits⟩
end
end LT.Paths


namespace LT.Sampling
open Real
noncomputable section

/-- Sharp scalar Bernoulli exponential-moment bound, including p = 0,1. -/
theorem exp_bound (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    1-p+p*exp t ≤ exp (p*t + t^2/8) := by
  let M : ℝ → ℝ := fun x => 1-p+p*exp x
  have pos (x : ℝ) : 0 < M x := by
    dsimp [M]
    rcases eq_or_lt_of_le hp with hh | hh
    · simp [← hh]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp') (mul_pos hh (exp_pos _))
  have dm (x : ℝ) : HasDerivAt M (p*exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul p).const_add _
  let D : ℝ → ℝ := fun x => p+x/4-p*exp x/M x
  have dD (x : ℝ) : HasDerivAt D (1/4-(p*exp x*M x-p*exp x*(p*exp x))/M x^2) x :=
    (((hasDerivAt_id' x).div_const 4).const_add p).sub
      (((Real.hasDerivAt_exp x).const_mul p).div (dm x) (pos x).ne')
  have inc : Monotone D := by
    apply monotone_of_deriv_nonneg (fun x => (dD x).differentiableAt)
    intro x
    rw [(dD x).deriv]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (pow_pos (pos x) 2)).mpr
    nlinarith only [sq_nonneg (M x-2*(p*exp x))]
  let G : ℝ → ℝ := fun x => p*x+x^2/8-log (M x)
  have dG (x : ℝ) : HasDerivAt G (D x) x := by
    have h := (((hasDerivAt_id' x).const_mul p).add
      (((hasDerivAt_id' x).pow 2).div_const 8)).sub ((dm x).log (pos x).ne')
    convert h using 1
    dsimp [D]
    ring
  have d0 : D 0 = 0 := by simp [D,M]
  have g0 : G 0 = 0 := by simp [G,M]
  have df : Differentiable ℝ G := fun x => (dG x).differentiableAt
  have hi : MonotoneOn G (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) df.continuous.continuousOn df.differentiableOn
    intro x hx
    rw [(dG x).deriv, ← d0]
    exact inc (show 0 ≤ x from interior_subset hx)
  have lo : AntitoneOn G (Set.Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _) df.continuous.continuousOn df.differentiableOn
    intro x hx
    rw [(dG x).deriv, ← d0]
    exact inc (show x ≤ 0 from interior_subset hx)
  apply (log_le_iff_le_exp (pos t)).mp
  apply sub_nonneg.mp
  change 0 ≤ G t
  rw [← g0]
  rcases le_total 0 t with h | h
  · exact hi (Set.mem_Ici.mpr le_rfl) h h
  · exact lo h (Set.mem_Iic.mpr le_rfl) h

structure Law (X : Type) [Fintype X] where
  mass : X → ℝ
  nn : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {A X Y : Type} [Fintype X] [Fintype Y] {m : ℕ}

namespace Law
def E (μ : Law X) (f : X → ℝ) : ℝ := ∑ x, μ.mass x * f x

theorem eAdd (μ : Law X) (f g : X → ℝ) :
    μ.E (fun x => f x + g x) = μ.E f + μ.E g := by
  simp only [E,mul_add,Finset.sum_add_distrib]

theorem eLe (μ : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.E f ≤ μ.E g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn x))

theorem eConst (μ : Law X) (a : ℝ) : μ.E (fun _ => a) = a := by
  rw [E,← Finset.sum_mul,μ.total,one_mul]

def bind (μ : Law X) (K : X → Law Y) : Law Y where
  mass y := ∑ x, μ.mass x * (K x).mass y
  nn y := Finset.sum_nonneg fun x _ => mul_nonneg (μ.nn x) ((K x).nn y)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,total,mul_one]

theorem eBind (μ : Law X) (K : X → Law Y) (f : Y → ℝ) :
    (μ.bind K).E f = μ.E (fun x => (K x).E f) := by
  simp only [E,bind,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def pure (x : X) : Law X := by
  classical
  exact ⟨fun y => if x = y then 1 else 0,by intro y; split <;> norm_num,by simp⟩

theorem ePure (x : X) (f : X → ℝ) : (pure x).E f = f x := by
  classical
  simp [E,pure]

def map (μ : Law X) (g : X → Y) := μ.bind (fun x => pure (g x))

theorem eMap (μ : Law X) (g : X → Y) (f : Y → ℝ) :
    (μ.map g).E f = μ.E (fun x => f (g x)) := by
  simp only [map,eBind,ePure]

theorem eqOfMass {μ ν : Law X} (eq : ∀ x, μ.mass x = ν.mass x) : μ = ν := by
  cases μ; cases ν
  congr 1
  exact funext eq

/-- Independent particles, possibly with different one-particle laws. -/
def product (p : Fin m → Law X) : Law (Fin m → X) where
  mass x := ∏ i, (p i).mass (x i)
  nn x := Finset.prod_nonneg (fun i _ => (p i).nn (x i))
  total := by
    rw [← Fintype.prod_sum (fun (i : Fin m) (x : X) => (p i).mass x)]
    simp [total]

def iid (μ : Law X) (m : ℕ) : Law (Fin m → X) := product (fun _ => μ)

theorem stepIid (μ : Law X) (K : X → Law Y) (m : ℕ) :
    (μ.iid m).bind (fun x => product (fun i => K (x i))) = (μ.bind K).iid m := by
  apply eqOfMass
  intro y
  simp only [bind, iid, product,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin m) (x : X) => μ.mass x * (K x).mass (y i))).symm

theorem factor (μ : Law X) (m : ℕ) (f : X → ℝ) :
    (μ.iid m).E (fun x => ∏ i, f (x i)) = (μ.E f)^m := by
  simp only [iid,product,E,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : X) => μ.mass x * f x)]
  simp

end Law

/-- Labeled independent samples and the concentration guarantee. -/
def Binary (f : X → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

theorem singleMoment (μ : Law X) (f : X → ℝ) (hf : Binary f) (t : ℝ) :
    μ.E (fun x => exp (t*f x)) ≤ exp (μ.E f*t + t^2/8) := by
  have pos : 0 ≤ μ.E f := by
    rw [← μ.eConst 0]
    exact μ.eLe (fun x => by rcases hf x with h | h <;> norm_num [h])
  have small : μ.E f ≤ 1 := by
    rw [← μ.eConst 1]
    exact μ.eLe (fun x => by rcases hf x with h | h <;> norm_num [h])
  have step (x : X) :
      μ.mass x * exp (t * f x) =
        μ.mass x - μ.mass x * f x + μ.mass x * f x * exp t := by
    rcases hf x with h | h <;> simp [h]
  apply le_trans _ (exp_bound _ pos small t)
  unfold Law.E
  simp only [step,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,μ.total]
  exact le_rfl

def average (f : X → ℝ) (x : Fin m → X) : ℝ := (∑ i, f (x i)) / m

def mark (m : ℕ) (e p t : ℝ) (s : ℝ) : ℝ :=
  exp (t * s + ((m:ℝ) * (-(t*p) - 4*e^2)))

theorem markBound (μ : Law X) (f : X → ℝ) (hf : Binary f) (m : ℕ)
    (e t : ℝ) (ht : t^2 = 16*e^2) :
    (μ.iid m).E (fun x => mark m e (μ.E f) t (∑ i, f (x i))) ≤ exp (-2 * (m:ℝ) * e^2) := by
  let c := (m:ℝ) * (-(t*μ.E f) - 4*e^2)
  have same (x : Fin m → X) :
      mark m e (μ.E f) t (∑ i, f (x i)) = (∏ i, exp (t*f (x i))) * exp c := by
    rw [mark,exp_add,Finset.mul_sum,exp_sum]
  calc
    _ = (μ.E (fun x => exp (t*f x)))^m * exp c := by
      rw [← μ.factor m (fun x => exp (t*f x))]
      simp only [same]
      simp only [Law.E,Finset.sum_mul,mul_assoc]
    _ ≤ (exp (μ.E f*t + t^2/8))^m * exp c := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ (singleMoment μ f hf t) _) (exp_pos c).le
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nn x) (exp_pos _).le)
    _ = _ := by
      rw [← exp_nat_mul,← exp_add,ht]
      congr 1
      unfold c
      ring

def loss (ε p a : ℝ) := if ε < |a-p| then (1 : ℝ) else 0

theorem markDominates (m : ℕ) (hm : 0 < m) (e p s : ℝ) (he : 0 < e) :
    loss e p (s / m) ≤ mark m e p (4*e) s + mark m e p (-4*e) s := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold loss mark
  split
  next h =>
    rcases lt_abs.mp h with h | h
    · apply le_add_of_le_of_nonneg _ (exp_pos _).le
      apply one_le_exp_iff.mpr
      have h' := (lt_div_iff₀ hm').mp (show e+p < s/m by linarith)
      linarith only [mul_pos he (sub_pos.mpr h')]
    · apply le_add_of_nonneg_of_le (exp_pos _).le
      apply one_le_exp_iff.mpr
      have h' := (div_lt_iff₀ hm').mp (show s/m < p-e by linarith)
      linarith only [mul_pos he (sub_pos.mpr h')]
  next => exact add_nonneg (exp_pos _).le (exp_pos _).le

theorem hoeffding (μ : Law X) (f : X → ℝ) (hf : Binary f) (hm : 0 < m)
    (e : ℝ) (he : 0 < e) :
    (μ.iid m).E (fun x => loss e (μ.E f) (average f x)) ≤ 2*exp (-2 * (m:ℝ) * e^2) := by
  rw [two_mul]
  refine le_trans ((μ.iid m).eLe (fun x =>
    markDominates m hm e (μ.E f) (∑ i, f (x i)) he)) ?_
  rw [Law.eAdd]
  exact add_le_add (markBound μ f hf m e (4*e) (by ring))
    (markBound μ f hf m e (-4*e) (by ring))

def sampleSize (e β : ℝ) : ℕ := ⌈log (2/β)/(2*e^2)⌉₊

theorem sampleSize_bound {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβ' : β ≤ 1) :
    0 < sampleSize e β ∧
    (sampleSize e β : ℝ) < log (2/β)/(2*e^2)+1 ∧
    2*exp (-2*(sampleSize e β : ℝ)*e^2) ≤ β := by
  have h : 1 < 2/β := (one_lt_div hβ).mpr (by linarith)
  have pos := div_pos (log_pos h) (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos he 2))
  have lower : log (2/β)/(2*e^2) ≤ (sampleSize e β : ℝ) := Nat.le_ceil _
  have hm : 0 < sampleSize e β := Nat.cast_pos.mp (pos.trans_le lower)
  refine ⟨hm, Nat.ceil_lt_add_one pos.le, ?_⟩
  rw [show -2*(sampleSize e β : ℝ)*e^2 = -((sampleSize e β:ℝ)*(2*e^2)) by ring,
    exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [mul_comm β,← div_le_iff₀ hβ,← log_le_iff_le_exp (by positivity)]
  exact (div_le_iff₀ (by positivity)).mp lower

/-- Counts use a restricted subtype so every online state has a representative. -/
def hist (x : Fin m → X) (a : X) : Fin (m+1) := by
  classical
  refine ⟨Fintype.card {i // x i = a}, Nat.lt_succ_of_le ?_⟩
  simpa using Fintype.card_subtype_le (fun i => x i = a)

def Hist (m : ℕ) (X : Type) := {c : X → Fin (m+1) // ∃ x : Fin m → X, hist x = c}

instance instHist : Fintype (Hist m X) := by
  classical
  unfold Hist
  infer_instance

theorem histCard (m : ℕ) (X : Type) [Fintype X] :
    Fintype.card (Hist m X) ≤ (m+1)^Fintype.card X := by
  classical
  unfold Hist
  simpa using Fintype.card_subtype_le (fun c : X → Fin (m+1) => ∃ x : Fin m → X, hist x = c)

def count (x : Fin m → X) : Hist m X := ⟨hist x, x, rfl⟩

def rep (c : Hist m X) : Fin m → X := Classical.choose c.property

omit [Fintype X] in
theorem count_rep (c : Hist m X) : count (rep c) = c :=
  Subtype.ext (Classical.choose_spec c.property)

omit [Fintype X] in
theorem count_eq (x y : Fin m → X) (h : count x = count y) :
    ∃ u : Equiv.Perm (Fin m), ∀ i, y (u i) = x i := by
  classical
  have hh : hist x = hist y := congrArg Subtype.val h
  have hc (a : X) :
      Fintype.card {i // x i = a} = Fintype.card {i // y i = a} :=
    congrArg Fin.val (congrFun hh a)
  let e := fun a => Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

omit [Fintype X] in
theorem count_perm (x : Fin m → X) (u : Equiv.Perm (Fin m)) :
    count (fun i => x (u i)) = count x := by
  classical
  apply Subtype.ext
  funext a
  apply Fin.ext
  exact Fintype.card_congr (Equiv.subtypeEquiv (p := fun i => x (u i) = a) (q := fun i => x i = a) u (fun _ => Iff.rfl))

omit [Fintype X] in
theorem sameCharge (f : X → ℝ) (x : Fin m → X) :
    average f (rep (count x)) = average f x := by
  obtain ⟨u,hu⟩ := count_eq x (rep (count x)) (count_rep _).symm
  unfold average
  rw [← Equiv.sum_comp u (fun i => f (rep (count x) i))]
  simp only [hu]

def transition (K : X → Law X) (c : Hist m X) : Law (Hist m X) :=
  (Law.product (fun i => K (rep c i))).map count

/-- Every test function of the next table has the same mean from every
labeling of the current table. This is exact, before any concentration step. -/
theorem transition_eq (K : X → Law X) (x : Fin m → X) (g : Hist m X → ℝ) :
    (transition K (count x)).E g =
      (Law.product (fun i => K (x i))).E (fun y => g (count y)) := by
  obtain ⟨u,hu⟩ := count_eq x (rep (count x)) (count_rep _).symm
  rw [transition, Law.eMap]
  let U : Equiv.Perm (Fin m → X) := u.arrowCongr (Equiv.refl X)
  have act (y : Fin m → X) : U y = (fun i => y (u.symm i)) := rfl
  simp only [Law.E]
  rw [← Equiv.sum_comp U (fun y => (Law.product (fun i => K (rep (count x) i))).mass y * g (count y))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [act, count_perm]
  simp only [Law.product]
  rw [← Equiv.prod_comp u (fun i => (K (rep (count x) i)).mass (y (u.symm i)))]
  simp only [hu,Equiv.symm_apply_apply]

/-- Input letters choose the next finite-state stochastic kernel. -/
def walk (K : A → X → Law X) (μ : Law X) (w : List A) : Law X :=
  w.foldl (fun ν a => ν.bind (K a)) μ

def init (m : ℕ) (μ : Law X) : Law (Hist m X) := (μ.iid m).map count

def read (f : X → ℝ) (c : Hist m X) : ℝ := average f (rep c)

theorem walk_eq (K : A → X → Law X) (m : ℕ) (μ : Law X) (w : List A)
    (g : Hist m X → ℝ) :
    (walk (fun a => transition (K a)) (init m μ) w).E g =
    ((walk K μ w).iid m).E (fun y => g (count y)) := by
  induction w using List.reverseRecOn generalizing g with
  | nil => exact (μ.iid m).eMap count g
  | append_singleton w a ih =>
    have snoc {Z : Type} [Fintype Z] (p : Law Z) (T : A → Z → Law Z) :
        walk T p (w ++ [a]) = (walk T p w).bind (T a) := by
      simp [walk]
    rw [snoc,snoc,Law.eBind,ih,← Law.stepIid,Law.eBind]
    simp only [transition_eq]

def Achieves (K : A → X → Law X) (μ : Law X) (r : X → ℝ)
    (bill : List A → ℝ) (e β : ℝ) :=
  ∀ w : List A, (walk K μ w).E (fun x => loss e (bill w) (r x)) ≤ β

/-- One machine works for all horizons; failure is bounded separately for each word. -/
theorem sampling (K : A → X → Law X) (μ : Law X) (f : X → ℝ) (hf : Binary f)
    {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβ' : β ≤ 1) :
    Achieves (fun a => transition (K a)) (init (sampleSize e β) μ) (read f)
      (fun w => (walk K μ w).E f) e β := by
  intro w
  rw [walk_eq]
  obtain ⟨hm,_,ht⟩ := sampleSize_bound he hβ hβ'
  simp only [read,sameCharge]
  exact (hoeffding _ _ hf hm _ he).trans ht

def slots (m : ℕ) := ⌈log ((m:ℝ)+1)/log 2⌉₊

theorem slots_fit (m : ℕ) : m+1 ≤ 2^(slots m) := by
  have a : 0 < log 2 := log_pos (by norm_num)
  have b : (log ((m:ℝ)+1)/log 2) ≤ slots m := Nat.le_ceil _
  have c := (div_le_iff₀ a).mp b
  have d : (m:ℝ)+1 ≤ 2^(slots m) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact c
  exact_mod_cast d

theorem fits (m : ℕ) (X : Type) [Fintype X] :
    Fintype.card (Hist m X) ≤ 2^(slots m * Fintype.card X) := by
  rw [pow_mul]
  exact (histCard m X).trans (Nat.pow_le_pow_left (slots_fit m) _)

theorem slots_le {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβ' : β ≤ 1) :
    (slots (sampleSize e β) : ℝ) <
      (log (2 + (log 2 + 1)/(2*e^2)) + log (1 + log (1/β))) / log 2 + 1 := by
  have a : 0 < log 2 := log_pos (by norm_num)
  have b : 0 ≤ log (1/β) := log_nonneg ((one_le_div hβ).mpr hβ')
  have c : 0 < 2*e^2 := by positivity
  let k := 2 + (log 2 + 1)/(2*e^2)
  have hk : 0 < k := by unfold k; positivity
  have d := (sampleSize_bound he hβ hβ').2.1
  rw [show 2/β = 2 * (1/β) by ring,log_mul (by norm_num) (by positivity)] at d
  have cmp : (sampleSize e β:ℝ)+1 ≤ k * (1 + log (1/β)) := by
    unfold k
    apply le_trans (add_le_add_left d.le 1)
    field_simp
    nlinarith only [mul_nonneg a.le b, mul_nonneg (sq_nonneg e) b]
  apply lt_of_lt_of_le (Nat.ceil_lt_add_one
    (div_nonneg (log_nonneg (by exact le_add_of_nonneg_left (Nat.cast_nonneg _))) a.le))
  exact add_le_add_left ((div_le_div_of_nonneg_right
    ((log_le_log (by positivity) cmp).trans (le_of_eq (log_mul hk.ne' (by positivity)))) a.le)) 1

/-! Instantiation with the single-charge ordered-pair task. -/
namespace Probe

abbrev Letter (A Q : Type) := Option A ⊕ (Q × Q)
abbrev State (Q : Type) := (Q × Q) ⊕ Bool
def ordinary (Q : Type) (x : List (Option A)) : List (Letter A Q) := x.map Sum.inl

def payoff {Q : Type} : State Q → ℝ
  | .inl _ => 0
  | .inr b => if b then 1 else 0

theorem binary (Q : Type) : Binary (@payoff Q) := by
  rintro (ij | b)
  · exact Or.inl rfl
  · cases b <;> simp [payoff]

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable (P : A → Matrix Q Q ℝ)

def Stochastic : Prop := (∀ a i j, 0 ≤ P a i j) ∧ (∀ a i, ∑ j, P a i j = 1)

variable (h : Stochastic P)

def start (Q : Type) [Fintype Q] [Nonempty Q] : Law (State Q) :=
  let unif : Law Q := {
    mass := fun _ => (Fintype.card Q : ℝ)⁻¹
    nn := fun _ => by positivity
    total := by
      have pos : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
      simp [pos.ne'] }
  unif.map (fun i => .inl (i,i))

def kernel (h₀ : Stochastic P) : Letter A Q → State Q → Law (State Q)
  | _, .inr b => Law.pure (.inr b)
  | .inr ij, .inl kl => Law.pure (.inr (decide (ij = kl)))
  | .inl none, .inl kl => Law.pure (.inl kl)
  | .inl (some a), .inl (i,k) =>
    let row : Law Q := {
      mass := fun j => (P a k j : ℝ)
      nn := fun j => by exact_mod_cast h₀.1 a k j
      total := by exact_mod_cast h₀.2 a k }
    row.map (fun j => .inl (i,j))

def word (x : List (Option A)) : Matrix Q Q ℝ := ((x.filterMap id).map P).prod

omit [Nonempty Q] in
theorem wordNone (x : List (Option A)) : word P (x ++ [none]) = word P x := by
  simp [word]

omit [Nonempty Q] in
theorem wordSome (x : List (Option A)) (a : A) :
    word P (x ++ [some a]) = word P x * P a := by
  simp [word]

theorem before (x : List (Option A)) (g : State Q → ℝ) :
    (walk (kernel P h) (start Q) (ordinary Q x)).E g =
    (Fintype.card Q : ℝ)⁻¹ * ∑ i, ∑ j, (word P x i j : ℝ) * g (.inl (i,j)) := by
  induction x using List.reverseRecOn generalizing g with
  | nil =>
    simp only [ordinary,List.map_nil,walk,List.foldl_nil,start,Law.eMap]
    rw [Finset.mul_sum]
    simp [Law.E,word,Matrix.one_apply,ite_mul]
  | append_singleton x a ih =>
    have next :
        walk (kernel P h) (start Q) (ordinary Q (x ++ [a])) =
        (walk (kernel P h) (start Q) (ordinary Q x)).bind (kernel P h (.inl a)) := by
      simp [walk,ordinary]
    rw [next,Law.eBind,ih]
    cases a with
    | none => simp only [wordNone,kernel,Law.ePure]
    | some a =>
      rw [wordSome]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [kernel,Law.eMap]
      simp only [Law.E,Matrix.mul_apply,
        Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]

theorem noCharge (x : List (Option A)) :
    (walk (kernel P h) (start Q) (ordinary Q x)).E payoff = 0 := by
  simp [before,payoff]

omit [Nonempty Q] in
theorem frozen (b : Bool) (z : List (Letter A Q)) :
    walk (kernel P h) (Law.pure (.inr b)) z = Law.pure (.inr b) := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have first :
        (Law.pure (.inr b)).bind (kernel P h a) = Law.pure (.inr b) := by
      apply Law.eqOfMass
      intro x
      change (Law.pure (Sum.inr b : State Q)).E (fun u => (kernel P h a u).mass x) = _
      rw [Law.ePure]
      rfl
    simp only [walk,List.foldl_cons,first]
    exact ih

theorem eWalk (K : A → X → Law X) (w : List A) (μ : Law X) (g : X → ℝ) :
    (walk K μ w).E g = μ.E (fun x => (walk K (Law.pure x) w).E g) := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simp [walk,Law.ePure]
  | append_singleton w a ih =>
    have step (ν : Law X) : walk K ν (w++[a]) = (walk K ν w).bind (K a) := by simp [walk]
    simp only [step,Law.eBind]
    exact ih _

theorem firstCharge (x : List (Option A)) (i j : Q) (z : List (Letter A Q)) :
    (walk (kernel P h) (start Q) (ordinary Q x ++ Sum.inr (i,j) :: z)).E payoff =
    (word P x i j : ℝ) / Fintype.card Q := by
  let U := walk (kernel P h) (start Q) (ordinary Q x)
  have step : walk (kernel P h) (start Q) (ordinary Q x ++ Sum.inr (i,j) :: z) =
      walk (kernel P h) (U.bind (kernel P h (.inr (i,j)))) z := by
    simp [U,walk]
  rw [step,eWalk,Law.eBind]
  unfold U
  rw [before]
  have hit (r t : Q) :
      (kernel P h (.inr (i,j)) (.inl (r,t))).E
        (fun u => (walk (kernel P h) (Law.pure u) z).E payoff) =
        if i = r then (if j = t then (1:ℝ) else 0) else 0 := by
    rw [kernel, Law.ePure, frozen, Law.ePure]
    by_cases a : i=r <;> by_cases b : j=t <;> simp [payoff,a,b]
  simp only [hit]
  simp [Finset.sum_ite_irrel,div_eq_mul_inv,mul_comm]


/-- All ordinary histories, all first probes and all continuations.
The per-word bound is not a simultaneous-success statement. -/
def Guarantee {Z : Type} [Fintype Z]
    (K : Letter A Q → Z → Law Z) (μ : Law Z) (r : Z → ℝ) (e β : ℝ) : Prop :=
  (∀ x, (walk K μ (ordinary Q x)).E (fun z => loss e 0 (r z)) ≤ β) ∧
  ∀ x i j (suffix : List (Letter A Q)),
    (walk K μ (ordinary Q x ++ Sum.inr (i,j) :: suffix)).E
      (fun z => loss e ((word P x i j : ℝ) / Fintype.card Q) (r z)) ≤ β

omit [DecidableEq Q] [Nonempty Q] in
theorem countBound (m : ℕ) :
    Fintype.card (Hist m (State Q)) ≤ 2^(slots m * (Fintype.card Q ^ 2 + 2)) := by
  simpa only [State,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,pow_two]
    using fits m (State Q)

theorem probeSampling {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβ' : β ≤ 1) :
    Guarantee P (fun a => transition (kernel P h a)) (init (sampleSize e β) (start Q))
      (read payoff) e β := by
  have ok := sampling (kernel P h) (start Q) payoff (binary Q) he hβ hβ'
  constructor
  · intro x
    have b := ok (ordinary Q x)
    simpa only [noCharge] using b
  · intro x i j suffix
    have b := ok (ordinary Q x ++ Sum.inr (i,j) :: suffix)
    simpa only [firstCharge] using b

include h in
theorem upper {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ (b : ℕ) (Z : Type) (_ : Fintype Z) (K : Letter A Q → Z → Law Z)
        (μ : Law Z) (r : Z → ℝ),
      (b:ℝ) < ((log (2 + (log 2+1)/(2*e^2)) + log (1+log (1/β))) / log 2 + 1)
            * ((Fintype.card Q:ℝ)^2 + 2) ∧
      Fintype.card Z ≤ 2^b ∧ Guarantee P K μ r e β := by
  let m := sampleSize e β
  refine ⟨slots m * (Fintype.card Q^2 + 2),Hist m (State Q),inferInstance,
    fun a => transition (kernel P h a),init m (start Q),read payoff,?_,countBound m,
      probeSampling P h he hβ hβ'⟩
  push_cast
  exact mul_lt_mul_of_pos_right (slots_le he hβ hβ') (by positivity)

end Probe


end
end LT.Sampling

/-! Randomized transition kernels can be realized with one common finite tape
per horizon. Exact agreement holds for each fixed input, not just its mean. -/
namespace LT.Sampling
noncomputable section
variable {I X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Law

def pair (μ : Law X) (ν : Law Y) : Law (X × Y) where
  mass xy := μ.mass xy.1 * ν.mass xy.2
  nn xy := mul_nonneg (μ.nn _) (ν.nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Law.total,mul_one]

theorem ePair (μ : Law X) (ν : Law Y) (g : X × Y → ℝ) :
    (μ.pair ν).E g = μ.E (fun x => ν.E (fun y => g (x,y))) := by
  simp only [E,pair,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

variable [Fintype I] [DecidableEq I]

def randomF (K : I → Law X) : Law (I → X) where
  mass s := ∏ i, (K i).mass (s i)
  nn s := Finset.prod_nonneg (fun i _ => (K i).nn _)
  total := by
    rw [← Fintype.prod_sum (fun i (x : X) => (K i).mass x)]
    simp only [Law.total,Finset.prod_const_one]

theorem marginal (K : I → Law X) (j : I) (g : X → ℝ) :
    (randomF K).E (fun f => g (f j)) = (K j).E g := by
  let t := fun (i : I) (x : X) => if i = j then g x else 1
  have eq (f : I → X) : ∏ i, t i (f i) = g (f j) := by simp [t]
  have each (i : I) :
      (∑ x, (K i).mass x * t i x) = if i = j then (K i).E g else 1 := by
    by_cases h : i = j
    · simp [h,t,E]
    · simp [h,t,total]
  calc
    _ = ∑ f : I → X, ∏ i, (K i).mass (f i) * t i (f i) := by
      simp only [E,randomF,Finset.prod_mul_distrib,eq]
    _ = ∏ i, ∑ x, (K i).mass x * t i x := (Fintype.prod_sum (fun (i : I) (x : X) => (K i).mass x * t i x)).symm
    _ = _ := by simp [each]

end Law

namespace Probe

variable {A Q : Type} [Fintype A] [Fintype Q]

/-- Keep the initial state as a parameter.  This allows an independent
random function at the next position without recording its values. -/
theorem suffixTape (H : ℕ) (K : Letter A Q → Z → Law Z) (r : Z → ℝ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (ν : Law Ω)
      (run : Ω → Z → List (Option A) → Z) (out : Ω → Z → Q → Q → ℝ),
      (∀ o s t x y, x.length = y.length → run o s x = run o t y →
        ∀ z, run o s (x++z) = run o t (y++z)) ∧
      ∀ s x, x.length = H → ∀ i j (g : ℝ → ℝ),
        ν.E (fun o => g (out o (run o s x) i j)) =
          (walk K (Law.pure s) (ordinary Q x ++ [Sum.inr (i,j)])).E (fun u => g (r u)) := by
  classical
  induction H with
  | zero =>
    let sample := fun k : (Q × Q) × Z => K (.inr k.1) k.2
    refine ⟨((Q×Q)×Z → Z),inferInstance,Law.randomF sample,fun _ s _ => s,
      fun f s i j => r (f ((i,j),s)),?_,?_⟩
    · exact fun _ _ _ _ _ _ eq _ => eq
    · intro s x hx i j g
      have nil := List.length_eq_zero_iff.mp hx
      subst x
      simp only [ordinary,List.map_nil,List.nil_append,walk,List.foldl_cons,List.foldl_nil,
        Law.eBind,Law.ePure]
      exact Law.marginal sample ((i,j),s) (fun u => g (r u))
  | succ H ih =>
    obtain ⟨Ω,fin,ν,run,out,st,est⟩ := ih
    let : Fintype Ω := fin
    let sample := fun k : Option A × Z => K (.inl k.1) k.2
    let F := (Option A × Z) → Z
    let run' (p : F × Ω) (s : Z) : List (Option A) → Z
      | [] => s
      | a::x => run p.2 (p.1 (a,s)) x
    refine ⟨F × Ω,inferInstance,(Law.randomF sample).pair ν,run',
      fun p => out p.2,?_,?_⟩
    · intro p s t x y eq e z
      cases x with
      | nil =>
        cases y with
        | nil => change s = t at e; rw [e]
        | cons => simp at eq
      | cons a x =>
        cases y with
        | nil => simp at eq
        | cons b y =>
          exact st p.2 (p.1 (a,s)) (p.1 (b,t)) x y (Nat.succ.inj eq) e z
    · intro s x hx i j g
      cases x with
      | nil => simp at hx
      | cons a x =>
        have len : x.length = H := Nat.succ.inj hx
        let w := ordinary Q x ++ [Sum.inr (i,j)]
        let test := fun u => (walk K (Law.pure u) w).E (fun y => g (r y))
        have goal :
            (walk K (Law.pure s) (ordinary Q (a::x) ++ [Sum.inr (i,j)])).E (fun u => g (r u))
              = (sample (a,s)).E test := by
          change (walk K ((Law.pure s).bind (K (.inl a))) w).E _ = _
          rw [eWalk, Law.eBind, Law.ePure]
        rw [goal,Law.ePair]
        calc
          _ = (Law.randomF sample).E (fun f => test (f (a,s))) := by
            congr 1
            funext f
            exact est (f (a,s)) x len i j g
          _ = _ := Law.marginal sample (a,s) test

theorem tester [DecidableEq Q] (P : A → Matrix Q Q ℝ) (K : Letter A Q → Z → Law Z)
    (μ : Law Z) (r : Z → ℝ) {ε β : ℝ} (ok : Guarantee P K μ r ε β) (H : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (M : LT.Quant.Tester A Q Z Ω),
      LT.Quant.Reliable (fun w i j => (w.map P).prod i j) ε β H M := by
  classical
  obtain ⟨Ω,fin,ν,run,out,st,est⟩ := suffixTape H K r
  let : Fintype Ω := fin
  let law := μ.pair ν
  let M : LT.Quant.Tester A Q Z (Z × Ω) :=
    { μ := law.mass
      nn := law.nn
      total := law.total
      run := fun p => run p.2 p.1
      stable := fun p => st p.2 p.1 p.1
      read := fun p => out p.2 }
  refine ⟨Z × Ω,inferInstance,M,?_⟩
  intro x hx i j
  let g := loss ε ((word P x i j : ℝ) / Fintype.card Q)
  let p₀ := fun (w : List A) (a b : Q) => (w.map P).prod a b
  have test (o : Z × Ω) :
      LT.Quant.bit (¬ LT.Quant.Acc p₀ ε M o x i j) =
      g (out o.2 (run o.2 o.1 x) i j) := by
    unfold LT.Quant.bit LT.Quant.Acc
    simp only [p₀,LT.Probe.erase, M,g,word,loss,not_le,abs_sub_comm]
  change law.E (fun o => LT.Quant.bit (¬ LT.Quant.Acc p₀ ε M o x i j)) ≤ β
  simp only [test]
  unfold law
  rw [Law.ePair]
  calc
    _ = (walk K μ (ordinary Q x ++ [Sum.inr (i,j)])).E (fun u => g (r u)) := by
      rw [eWalk]
      congr 1
      funext s
      exact est s x hx i j g
    _ ≤ β := ok.2 x i j []

theorem tapeUpper [DecidableEq Q] [Nonempty Q] (P : A → Matrix Q Q ℝ)
    (h : Stochastic P) {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ (b : ℕ) (Z : Type) (_ : Fintype Z),
      (b:ℝ) < ((Real.log (2 + (Real.log 2+1)/(2*e^2)) +
        Real.log (1+Real.log (1/β))) / Real.log 2 + 1) * ((Fintype.card Q:ℝ)^2 + 2) ∧
      Fintype.card Z ≤ 2^b ∧
      ∀ H : ℕ, ∃ (Ω : Type) (_ : Fintype Ω) (M : LT.Quant.Tester A Q Z Ω),
        LT.Quant.Reliable (fun w i j => (w.map P).prod i j) e β H M := by
  obtain ⟨b,Z,fin,K,μ,r,le,sz,ok⟩ := upper P h he hβ hβ'
  let : Fintype Z := fin
  exact ⟨b,Z,fin,le,sz,tester P K μ r ok⟩


end Probe
end
end LT.Sampling




namespace LT.Speed
open LT.Graph LT.Lower LT.Inv LT.Sem LT.PowerBridge
noncomputable section

variable {Q A : Type} [Fintype Q]

private theorem weighted (w : Q → ℝ) (v : Q → ℂ)
    (nn : ∀ k, 0 ≤ w k) {R : ℝ} (cap : ∀ k, 0 < w k → ‖v k‖ ≤ R) :
    ‖∑ k, (w k:ℂ)*v k‖ ≤ (∑ k, w k)*R := by
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rcases (nn k).eq_or_lt with e | h
  · simp [← e]
  rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (cap k h) h.le

private theorem strip (w : Q → ℝ) (v : Q → ℂ) (nn : ∀ k, 0 ≤ w k)
    (sum : ∑ k, w k = 1) {b : ℝ} (pos : 0 < b) (t : Q) (hb : b ≤ w t) :
    ∃ u : Q → ℝ, (∀ k, 0 ≤ u k) ∧ (∑ k, u k = 1-b) ∧
      (∀ k, 0 < u k → 0 < w k) ∧
      ∑ k, (u k:ℂ) * v k = (∑ k, (w k:ℂ) * v k) - (b:ℂ) * v t := by
  classical
  let u := fun k => w k - if k = t then b else 0
  refine ⟨u,?_,?_,?_,?_⟩
  · intro k
    by_cases h : k = t
    · subst k; simpa [u] using sub_nonneg.mpr hb
    · simpa [u,h] using nn k
  · simp [u,Finset.sum_sub_distrib,sum]
  · intro k h
    by_cases e : k = t
    · subst k; exact pos.trans_le hb
    · simpa [u,e] using h
  · simp [u,sub_mul,Finset.sum_sub_distrib,apply_ite Complex.ofReal,ite_mul]

private theorem contract (u w : Q → ℝ) (v : Q → ℂ)
    (nn : ∀ k, 0 ≤ u k) (nn' : ∀ k, 0 ≤ w k)
    {s D : ℝ} (hs : 0 < s) (sum : ∑ k, u k = s) (sum' : ∑ k, w k = s)
    (cap : ∀ k r, 0 < u k → 0 < w r → ‖v k - v r‖ ≤ D) :
    ‖(∑ k, (u k:ℂ) * v k) - (∑ k, (w k:ℂ) * v k)‖ ≤ s * D := by
  let U := ∑ k, (u k:ℂ) * v k
  have one (r : Q) (rp : 0 < w r) : ‖U - (s:ℂ) * v r‖ ≤ s * D := by
    have e := weighted u (fun k => v k-v r) nn (fun k hp => cap k r hp rp)
    rw [sum] at e
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Complex.ofReal_sum,sum] at e
    exact e
  have e := weighted w (fun r => U - (s:ℂ)*v r) nn' one
  rw [sum'] at e
  have id (r) : (w r : ℂ) * (U - (s:ℂ)*v r) = (w r : ℂ)*U - (s:ℂ)*((w r:ℂ)*v r) :=
    by ring
  simp only [id,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,←Complex.ofReal_sum,sum'] at e
  rw [← mul_sub, Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at e
  exact le_of_mul_le_mul_left e hs

private theorem localGap (a : Q → Q → ℝ) (nn : ∀ i k, 0 ≤ a i k)
    (sum : ∀ i, ∑ k, a i k = 1) {l e : Rel Q} (g : Good l e)
    (supp : ∀ i k, e i k ↔ 0 < a i k)
    {b : ℝ} (pos : 0 < b) (small : b < 1) (th : ∀ i j, l i j → b ≤ a i j)
    (z : ℂ) (v : Q → ℂ) (hv : v ≠ 0)
    (eig : ∀ i, ∑ j, (a i j:ℂ)*v j = z*v i) (hz : ‖z‖ < 1) : ‖z‖ ≤ 1-b := by
  classical
  have tot : Serial e := by
    intro i
    obtain ⟨j,ij⟩ := g.total i
    exact ⟨j,g.incl ij⟩
  have self (r : Q) (hr : Recurrent e r) : e r r := by
    obtain ⟨k,rk⟩ := tot r
    exact g.highTrans rk (hr k rk)
  by_cases h : ∃ r k, Recurrent e r ∧ e r k ∧ v r ≠ v k
  · obtain ⟨r,k,hr,rk,ne⟩ := h
    let B := Finset.univ.filter (fun p : Q × Q => e r p.1 ∧ e r p.2)
    have mem (x y) : (x,y) ∈ B ↔ e r x ∧ e r y := by simp [B]
    obtain ⟨⟨i,j⟩,ij,maximal⟩ := Finset.exists_max_image B (fun p => ‖v p.1-v p.2‖)
      ⟨(r,k),(mem r k).mpr ⟨self r hr,rk⟩⟩
    obtain ⟨ri,rj⟩ := (mem i j).mp ij
    obtain ⟨t,_,_,ht⟩ := rowColumn g Finset.univ.toList (by simp) hr
    obtain ⟨u,un,us,up,ue⟩ := strip (a i) v (nn i) (sum i) pos t (th i t (ht i ri))
    obtain ⟨w,wn,ws,wp,we⟩ := strip (a j) v (nn j) (sum j) pos t (th j t (ht j rj))
    have d : 0 < ‖v i - v j‖ :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le
        (maximal (r,k) ((mem r k).mpr ⟨self r hr,rk⟩))
    have bound (x y : Q) (xp : 0 < u x) (yp : 0 < w y) :
        ‖v x - v y‖ ≤ ‖v i - v j‖ :=
      maximal (x,y) ((mem x y).mpr ⟨g.highTrans ri ((supp i x).mpr (up x xp)),
        g.highTrans rj ((supp j y).mpr (wp y yp))⟩)
    have c := contract u w v un wn (sub_pos.mpr small) us ws bound
    rw [ue,we,eig,eig,sub_sub_sub_cancel_right,← mul_sub,Complex.norm_mul] at c
    exact le_of_mul_le_mul_right c d
  · have zero (r : Q) (hr : Recurrent e r) : v r = 0 := by
      have constant (j : Q) : (a r j:ℂ)*v j = (a r j:ℂ)*v r := by
        rcases (nn r j).eq_or_lt with e | lt
        · simp [← e]
        · rw [show v r = v j from Classical.byContradiction (fun ne =>
            h ⟨r,j,hr,(supp r j).mpr lt,ne⟩)]
      have eq := eig r
      simp only [constant,← Finset.sum_mul,← Complex.ofReal_sum,sum,Complex.ofReal_one,one_mul] at eq
      have zne : 1-z ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e, norm_one] at hz; exact (lt_irrefl _ hz))
      exact (mul_eq_zero.mp (show (1-z)*v r = 0 by rw [sub_mul,one_mul,←eq,sub_self])).resolve_left zne
    let : Nonempty Q := by
      by_contra h
      exact hv (funext (fun i => False.elim (h ⟨i⟩)))
    obtain ⟨i,ip,mx⟩ := LT.Spec.maxComponent v hv
    obtain ⟨t,it,rt⟩ := enterHigh g Finset.univ.toList (by simp) i
    obtain ⟨u,un,us,_,ue⟩ := strip (a i) v (nn i) (sum i) pos t (th i t it)
    have c := weighted u v un (fun k _ => mx k)
    rw [us,ue,eig,zero t rt,mul_zero,sub_zero,Complex.norm_mul] at c
    exact le_of_mul_le_mul_right c ip

variable {p : Table A Q} {qs : List Q} {d : ℝ}

/-- A finite, repetition-free listing of the generated extended monoid. -/
def ListsPairs (p : Table A Q) (G : List (Rel Q × Rel Q)) : Prop :=
  G.Nodup ∧ ∀ l e, (l,e) ∈ G ↔ Generated p l e

omit [Fintype Q] in
theorem listPairs (s : System p qs d) : ∃ G, ListsPairs p G := by
  classical
  obtain ⟨rs,all⟩ := Adapter.relationsListed qs s.full
  let R := rs.toFinset.filter fun t => Generated p t.1 t.2
  refine ⟨R.toList,Finset.nodup_toList R,?_⟩
  intro l e
  simp [R,all]

omit [Fintype Q] in
private theorem genPow {l e : Rel Q} (g : Generated p l e)
    (n : ℕ) : Generated p (power l (n+1)) (power e (n+1)) := by
  induction n with
  | zero =>
    rw [show power l (0+1) = l from Adapter.leftRel l,
        show power e (0+1) = e from Adapter.leftRel e]
    exact g
  | succ n ih => exact Generated.mul ih g

omit [Fintype Q] in
private theorem factorialIdem {G : List (Rel Q × Rel Q)} (list : ListsPairs p G)
    {l e : Rel Q} (g : Generated p l e) :
    Idempotent (power l (fac G.length)) ∧ Idempotent (power e (fac G.length)) := by
  obtain ⟨i,j,lt,le,eq⟩ := LT.Inv.collisionBy G
    (fun n => (power l (n+1), power e (n+1))) (fun n _ => (list.2 _ _).mpr (genPow g n))
  let k := j-i
  have pos : 0 < k := by unfold k; omega
  obtain ⟨a,ha⟩ := LT.Inv.multiple k G.length pos (by unfold k; omega)
  have bn := (LT.Inv.facBounds G.length).2
  have idem (r : Rel Q) (h : power r (i+1) = power r (j+1)) :
      Idempotent (power r (fac G.length)) := by
    let b := fac G.length
    have period (u : ℕ) : power r b = power r (b + u*k) := by
      induction u with
      | zero => rw [Nat.zero_mul,Nat.add_zero]
      | succ u ih =>
        rw [Nat.succ_mul,← Nat.add_assoc]
        refine ih.trans ?_
        let t := b+u*k-(i+1)
        have s := congrArg (fun m => comp m (power r t)) h
        change comp _ _ = comp _ _ at s
        rw [←powerAdd,←powerAdd,show i+1+t = b+u*k by unfold t b; omega,
          show j+1+t = b+u*k+k by unfold t b k; omega] at s
        exact s
    have ph := period a
    rw [←ha] at ph
    exact Adapter.idemOf ((powerAdd r b b).symm.trans ph.symm)
  exact ⟨idem l (congrArg Prod.fst eq), idem e (congrArg Prod.snd eq)⟩

omit [Fintype Q] in
private theorem pathPow (s : System p qs d) (w : List A) {l e : Rel Q}
    (ex : Exact p w e) {δ : ℝ} (pos : 0 < δ) (th : ∀ i j, l i j → δ ≤ p w i j)
    (n : ℕ) (hn : 0 < n) :
    Exact p (blocks w n) (power e n) ∧
    ∀ i j, power l n i j → δ^n ≤ p (blocks w n) i j := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show power l 1 = l from Adapter.leftRel l,show power e 1 = e from Adapter.leftRel e,
      pow_one,show blocks w 1 = w by simp [blocks]]
    exact ⟨ex,th⟩
  | succ n hn ih =>
    rw [LT.Inv.blockSnoc]
    refine ⟨exactProd s.toLaw ih.1 ex,?_⟩
    intro i j ij
    obtain ⟨t,it,tj⟩ := ij
    rw [pow_succ]
    exact (mul_le_mul (ih.2 i t it) (th t j tj) pos.le (s.nn _ _ _)).trans
      (onePath s.toLaw (blocks w n) w i t j)

private theorem stochastic (s : System p qs d) (w : List A) (i : Q) :
    ∑ j, (p w i j : ℝ) = 1 := by
  classical
  have full : qs.toFinset = Finset.univ := by ext x; simp [s.full x]
  have e (xs : List Q) :
      mass (p w i) xs = mean (p w i) (fun _ => 1) xs := by
    induction xs with
    | nil => rfl
    | cons k xs ih => rw [mass,mean,mul_one,ih]
  have h := s.unitMass w i
  rw [e, LT.Closure.explicitMean _ s.nodup,full] at h
  simp only [mul_one] at h
  exact_mod_cast h

/-- Exact power inequality for each generated monoid and any uniform root floor. -/
theorem powerGap (s : System p qs d) (safe : Leaktight p)
    {G : List (Rel Q × Rel Q)} (list : ListsPairs p G)
    {δ : ℝ} (pos : 0 < δ) (small : δ < 1)
    (root : ∀ w, ∃ l e, Generated p l e ∧ Exact p w e ∧ ∀ i j, l i j → δ ≤ p w i j)
    (w : List A) (z : ℂ) (v : Q → ℂ) (hv : v ≠ 0)
    (eig : ∀ i, ∑ j, (p w i j:ℂ)*v j = z*v i) (hz : ‖z‖ < 1) :
    ‖z‖ ^ fac G.length ≤ 1 - (δ:ℝ)^fac G.length := by
  let b := fac G.length
  have hb : 0 < b := (LT.Inv.facBounds G.length).1
  obtain ⟨l,e,g,ex,th⟩ := root w
  obtain ⟨il,ie⟩ := factorialIdem list g
  have gp : Generated p (power l b) (power e b) := by
    have h := genPow g (b-1)
    rw [Nat.sub_add_cancel hb] at h
    exact h
  obtain ⟨tot,inc⟩ := validGenerated s gp
  have good := ofIdempotent tot il ie (fun {i j} ij => inc i j ij) (safe _ _ gp il ie)
  obtain ⟨exb,thb⟩ := pathPow s w ex pos th b hb
  have eig' := Spec.eigPowers p (Closure.wp p) Closure.one (Closure.step s) w z v eig b hb
  have dp : 0 < (δ:ℝ) := by exact_mod_cast pos
  have ds : (δ:ℝ) < 1 := by exact_mod_cast small
  rw [← Complex.norm_pow]
  apply localGap (fun i j => (p (blocks w b) i j:ℝ)) _ (stochastic s _) good _
    (pow_pos dp b) (pow_lt_one₀ dp.le ds hb.ne') _ _ v hv
  · intro i
    exact eig' i
  · rw [Complex.norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hb.ne'
  · intro i j
    exact_mod_cast s.nn (blocks w b) i j
  · intro i j
    exact_mod_cast exb i j
  · intro i j ij
    exact_mod_cast thb i j ij

/-- The gap is 1−ρ with ρ the nonnegative b-th root of 1−δ^b.
The second conjunct uses an explicit lower bound for the same gap. -/
private theorem rootEstimate (b : ℕ) (hb : 0 < b) {δ : ℝ} (pos : 0 < δ) (small : δ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ρ ^ b = 1-δ^b ∧ δ^b / b ≤ 1-ρ := by
  have bp := pow_pos pos b
  have bs := pow_lt_one₀ pos.le small hb.ne'
  have h := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    ((continuous_id.pow b : Continuous (fun x : ℝ => x^b)).continuousOn)
  have mem : 1-δ^b ∈ Set.Icc ((0:ℝ)^b) ((1:ℝ)^b) := by
    rw [zero_pow hb.ne', one_pow]
    exact ⟨sub_nonneg.mpr bs.le,sub_le_self _ bp.le⟩
  obtain ⟨ρ,⟨lo,hi⟩,eq⟩ := h mem
  change ρ^b = 1-δ^b at eq
  refine ⟨ρ,lo,hi.lt_of_ne ?_,eq,?_⟩
  · intro e
    rw [e,one_pow] at eq
    linarith only [eq,bp]
  · have ber := one_add_mul_le_pow (show -2 ≤ ρ - 1 by linarith only [lo]) b
    rw [add_sub_cancel] at ber
    apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
    linarith only [ber,eq]

/-- Full formula, with the actual cardinality of the generated monoid. -/
theorem uniform (s : System p qs d) (safe : SemanticLeaktight p) :
    ∃ (G : List (Rel Q × Rel Q)) (H : ℕ) (δ : ℝ) (ρ : ℝ),
      ListsPairs p G ∧ (∀ w, ∃ l e, RawTree p H w l e) ∧
      δ = floorAt d H / 2 ∧ 0 < δ ∧ δ ≤ 1/2 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ρ ^ fac G.length = 1-(δ:ℝ)^fac G.length ∧
      (δ:ℝ)^fac G.length / fac G.length ≤ 1-ρ ∧
      ∀ (w : List A) (z : ℂ) (v : Q → ℂ), v ≠ 0 →
        (∀ i, ∑ j, (p w i j:ℂ)*v j = z*v i) → ‖z‖ = 1 ∨ ‖z‖ ≤ ρ := by
  obtain ⟨G,list⟩ := listPairs s
  obtain ⟨H,trees⟩ := factorizeSystem s
  let δ := floorAt d H / 2
  have lim := bounds s.pos s.small H
  have dpos : 0 < δ := half_pos lim.1
  have dhi : δ ≤ 1/2 := div_le_div_of_nonneg_right (lim.2.trans s.small) (by norm_num)
  have ds : δ < 1 := dhi.trans_lt (by norm_num)
  let b := fac G.length
  have hb : 0 < b := (LT.Inv.facBounds G.length).1
  obtain ⟨ρ,lo,hi,eq,lower⟩ := rootEstimate b hb (δ := (δ:ℝ))
    (by exact_mod_cast dpos) (by exact_mod_cast ds)
  refine ⟨G,H,δ,ρ,list,trees,rfl,dpos,dhi,lo,hi,eq,lower,?_⟩
  have alg := toAlgebraic s safe
  have root (w : List A) :
      ∃ l e, Generated p l e ∧ Exact p w e ∧ ∀ i j, l i j → δ ≤ p w i j := by
    obtain ⟨l,e,raw⟩ := trees w
    obtain ⟨g,t⟩ := labelRaw s alg raw
    obtain ⟨ex,th⟩ := lowerBound s.toLaw t
    exact ⟨l,e,g,ex,fun i j ij => (half_le_self lim.1.le).trans (th i j ij)⟩
  intro w z v hv eig
  have closed : ‖z‖ ≤ 1 := by
    let : Nonempty Q := ⟨s.start⟩
    obtain ⟨i,pos,mx⟩ := LT.Spec.maxComponent v hv
    have a := weighted (fun k => (p w i k:ℝ)) v
      (fun k => by exact_mod_cast s.nn w i k) (fun k _ => mx k)
    simp only [stochastic s w i,eig,Complex.norm_mul] at a
    exact le_of_mul_le_mul_right a pos
  rcases closed.eq_or_lt with e | h
  · exact Or.inl e
  right
  have ph := powerGap s alg list dpos ds root w z v hv eig h
  have bound : ‖z‖^b ≤ ρ^b := by rw [eq]; exact ph
  exact le_of_pow_le_pow_left₀ hb.ne' lo bound

end
end LT.Speed
namespace LT.Sem
open Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

/-- All entries have small oscillation on each fibre of one morphism
into a finite monoid. No topology on the alphabet is used. -/
def FiniteFibres (p : Table A Q) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ (S : Type) (_ : Monoid S) (_ : Fintype S) (h : List A → S),
    h [] = 1 ∧ (∀ x y, h (x ++ y) = h x * h y) ∧
    ∀ x y, h x = h y → ∀ i j, |(p x i j : ℝ) - (p y i j : ℝ)| < t

theorem fibresIff : FiniteFibres p ↔ RealMatrixApprox p := by
  classical
  constructor
  · intro fib t ht
    obtain ⟨S,m,f,h,unit,prod,small⟩ := fib t ht
    let M : Machine A := ⟨S, Finset.univ.toList, by simp, 1, fun q a => q * h [a]⟩
    have eval (w : List A) (q : S) : w.foldl M.step q = q * h w := by
      induction w generalizing q with
      | nil => simp [unit]
      | cons a w ih =>
        change w.foldl M.step (q * h [a]) = q * h ([a] ++ w)
        rw [ih,prod,mul_assoc]
    have run (w : List A) : M.run w = h w := by
      change w.foldl M.step (1:S) = h w
      rw [eval,one_mul]
    have pick (q : S) : ∃ x, ∀ y, h y = q → h x = q := by
      by_cases e : ∃ x, h x = q
      · obtain ⟨x,hx⟩ := e
        exact ⟨x,fun _ _ => hx⟩
      · exact ⟨[],fun y hy => False.elim (e ⟨y,hy⟩)⟩
    choose rep reps using pick
    refine ⟨M,fun q i j => (p (rep q) i j : ℝ),?_⟩
    intro w i j
    rw [run]
    exact small w (rep (h w)) (reps (h w) w rfl).symm i j
  · intro approx t ht
    obtain ⟨M,out,h⟩ := approx (t/2) (half_pos ht)
    let _ : Fintype M.Q := Fintype.ofList M.states M.full
    let _ : Monoid (M.Q → M.Q) := {
      one := id
      mul := fun f g q => g (f q)
      one_mul := fun _ => rfl
      mul_one := fun _ => rfl
      mul_assoc := fun _ _ _ => rfl }
    let F := fun (w : List A) (q : M.Q) => w.foldl M.step q
    refine ⟨M.Q → M.Q,inferInstance,inferInstance,F,rfl,?_,?_⟩
    · intro x y
      funext q
      exact List.foldl_append
    · intro x y eq i j
      have run : M.run x = M.run y := congrFun eq M.init
      have lo := h x i j
      rw [run] at lo
      refine (abs_sub_le _ (out (M.run y) i j) _).trans_lt ?_
      rw [abs_sub_comm (out (M.run y) i j)]
      linarith only [lo,h y i j]

theorem fibresLeaktight (s : System p qs d) : FiniteFibres p ↔ RealLeaktight p :=
  fibresIff.trans (realMatrixIff s)

end LT.Sem

namespace LT.Inv
variable {A : Type}

/-- A factorial power and its square agree on every finite output machine. -/
theorem facDouble (M : Machine A) (w : List A) (n : Nat) (hn : M.states.length ≤ n) :
    M.run (blocks w (fac n)) = M.run (blocks w (fac n + fac n)) := by
  let f := fun t : Nat => M.run (blocks w t)
  obtain ⟨i,j,lt,le,eq⟩ := collisionBy M.states f (fun _ _ => M.full _)
  let k := j-i
  have pos : 0 < k := by unfold k; omega
  have step (u : Nat) : f (u+1) = w.foldl M.step (f u) := by
    unfold f Machine.run
    rw [blockSnoc,List.foldl_append]
  have go (u : Nat) : f (i+u) = f (j+u) := by
    induction u with
    | zero => exact eq
    | succ u ih => rw [Nat.add_succ,Nat.add_succ,step,step,ih]
  have period (t : Nat) (hi : i ≤ t) (a : Nat) : f t = f (t + a*k) := by
    induction a with
    | zero => rw [Nat.zero_mul,Nat.add_zero]
    | succ a ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      refine ih.trans ?_
      have h := go ((t + a*k) - i)
      rw [show i+(t+a*k-i) = t+a*k by omega,
        show j+(t+a*k-i) = t+a*k+k by unfold k; omega] at h
      exact h
  obtain ⟨a,ha⟩ := multiple k n pos (by unfold k; omega)
  have bn := (facBounds n).2
  have u := period (fac n) (by omega) a
  rw [← ha] at u
  exact u

end LT.Inv

namespace LT.Closure
open Filter Topology LT.Inv LT.Sem LT.Lower
noncomputable section
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
  [Fintype Q] [DecidableEq Q]

/-- The closure is stable under every factorial power. -/
theorem fpowMem (s : System p qs d) {X : Q → Q → ℝ} (hx : X ∈ carrier p) (n : ℕ) :
    fpow n X ∈ carrier p := by
  have c : Continuous (fpow (Q := Q) n) :=
    continuous_pi (fun i => continuous_pi (fun j => contF n i j))
  refine closure_minimal (t := fpow n ⁻¹' carrier p) ?_ (isClosed_closure.preimage c) hx
  rintro _ ⟨w,rfl⟩
  change fpow n (entries p w) ∈ carrier p
  apply subset_closure
  exact ⟨blocks w (fac n),funext (fun i => funext (fun j => (wordF s w n i j).symm))⟩

theorem omegaMem (s : System p qs d) {X Y : Q → Q → ℝ} (hx : X ∈ carrier p)
    (conv : Tendsto (fun k => fpow k X) atTop (𝓝 Y)) : Y ∈ carrier p :=
  isClosed_closure.mem_of_tendsto conv (Eventually.of_forall (fpowMem s hx))

/-- Squaring the factorial power has uniformly small entrywise effect. -/
theorem approxIdem (s : System p qs d) (safe : RealLeaktight p)
    (t : ℝ) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ X ∈ carrier p, ∀ i j,
      dist (((Matrix.of (fpow n X))^2) i j) (fpow n X i j) ≤ t := by
  obtain ⟨M,out,small⟩ := (realMatrixIff s).mpr safe (t/2) (half_pos ht)
  refine ⟨M.states.length,?_⟩
  intro n hn X hx i j
  have c : Continuous (fpow (Q := Q) n) :=
    continuous_pi (fun a => continuous_pi (fun b => contF n a b))
  refine closure_minimal (t := {Y | dist (((Matrix.of (fpow n Y))^2) i j) (fpow n Y i j) ≤ t})
    ?_ (isClosed_le (((contPower 2 i j).comp c).dist (contF n i j)) continuous_const) hx
  rintro _ ⟨w,rfl⟩
  let V := entries p w
  change dist (((Matrix.of (fpow n V))^2) i j) (fpow n V i j) ≤ t
  have e : Matrix.of (fpow n V) = (Matrix.of V)^fac n := by
    rw [facEq]
    rfl
  rw [e,pow_two,← pow_add]
  have pos : 0 < fac n := by rw [facEq]; exact Nat.factorial_pos _
  unfold V
  rw [powerEntry s w _ (by omega),wordF s,Real.dist_eq]
  unfold wp
  have lo := small (blocks w (fac n)) i j
  rw [facDouble M w n hn] at lo
  refine (abs_sub_le _ (out (M.run (blocks w (fac n + fac n))) i j) _).trans ?_
  rw [abs_sub_comm (out (M.run (blocks w (fac n + fac n))) i j)]
  linarith only [lo,small (blocks w (fac n + fac n)) i j]

theorem omegaIdem (s : System p qs d) (safe : RealLeaktight p)
    {X Y : Q → Q → ℝ} (hx : X ∈ carrier p)
    (conv : Tendsto (fun k => fpow k X) atTop (𝓝 Y)) :
    Matrix.of Y * Matrix.of Y = Matrix.of Y := by
  rw [← pow_two]
  ext i j
  have conv2 := (contPower 2 i j).continuousAt.tendsto.comp conv
  have conv1 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv i) j)
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  by_contra! h
  obtain ⟨N,hN⟩ := approxIdem s safe _ (half_pos h)
  apply (half_lt_self h).not_ge
  apply le_of_tendsto (conv2.dist conv1)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN n hn X hx i j

/-- A continuous retraction of the closure onto its idempotent matrices,
obtained by taking factorial powers. -/
def OmegaRetraction (p : Table A Q) : Prop :=
  ∃ Ω : (Q → Q → ℝ) → Q → Q → ℝ, ContinuousOn Ω (carrier p) ∧
    ∀ X ∈ carrier p, Tendsto (fun k => fpow k X) atTop (𝓝 (Ω X)) ∧
      Ω X ∈ carrier p ∧ Matrix.of (Ω X) * Matrix.of (Ω X) = Matrix.of (Ω X) ∧
      (Matrix.of X * Matrix.of X = Matrix.of X → Ω X = X) ∧ Ω (Ω X) = Ω X

theorem retractionIff (s : System p qs d) : OmegaRetraction p ↔ RealLeaktight p := by
  constructor
  · rintro ⟨Ω,c,h⟩
    exact semantic_iff_real.mp (omegaReverse s ⟨Ω,c,fun X hx => (h X hx).1⟩)
  · intro safe
    obtain ⟨Ω,c,h⟩ := omegaForward s (semantic_iff_real.mpr safe)
    have fix (X) (hx : X ∈ carrier p) (e : Matrix.of X * Matrix.of X = Matrix.of X) : Ω X = X := by
      have every (n : ℕ) (pos : 0 < n) : Matrix.of X ^ n = Matrix.of X := by
        change 1 ≤ n at pos
        induction n,pos using Nat.le_induction with
        | base => exact pow_one _
        | succ n _ ih => rw [pow_succ,ih,e]
      apply tendsto_nhds_unique (h X hx)
      refine tendsto_const_nhds.congr' (Eventually.of_forall ?_)
      intro k
      funext i j
      exact congrArg (fun M : Matrix Q Q ℝ => M i j) (every k.factorial (Nat.factorial_pos k)).symm
    refine ⟨Ω,c,?_⟩
    intro X hx
    have mem := omegaMem s hx (h X hx)
    have idem := omegaIdem s safe hx (h X hx)
    exact ⟨h X hx,mem,idem,fix X hx,fix (Ω X) mem idem⟩

end
end LT.Closure


namespace LT.Quant
open Real
noncomputable section

/-- Natural log reliability scale, including exact answers at β=0. -/
def demand (H : ℕ) (β : ℝ) : ℝ :=
  if β = 0 then H else min (H:ℝ) (log (1/β))

def rate (H : ℕ) (β : ℝ) : ℝ := 1 + log (1 + demand H β)

private theorem demand_nn (H : ℕ) {β : ℝ} (bn : 0 ≤ β) (b1 : β ≤ 1) :
    0 ≤ demand H β := by
  rcases bn.eq_or_lt with rfl | bp
  · simp [demand]
  rw [demand,ite_eq_right bp.ne']
  exact le_min (Nat.cast_nonneg _) (log_nonneg ((le_div_iff₀ bp).mpr (by simpa)))

theorem one_le_rate (H : ℕ) {β : ℝ} (bn : 0 ≤ β) (b1 : β ≤ 1) :
    1 ≤ rate H β := le_add_of_nonneg_right (log_nonneg
      (le_add_of_nonneg_right (demand_nn H bn b1)))

private theorem logNatBound (H : ℕ) : (Nat.log 2 H : ℝ) ≤ 2 * log (1+(H:ℝ)) := by
  have le : (2:ℝ)^(Nat.log 2 H) ≤ 1 + (H:ℝ) := by
    by_cases z : H = 0
    · simp [z]
    exact (show (2:ℝ)^Nat.log 2 H ≤ (H:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 z).trans
      (le_add_of_nonneg_left zero_le_one)
  have h := log_le_log (by positivity) le
  rw [log_pow] at h
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at l
  linarith only [h,mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ log 2 by linarith) (Nat.cast_nonneg (α := ℝ) (Nat.log 2 H))]

private theorem absorbHeight (h H : ℕ) :
    (h:ℝ) * log ((Nat.log 2 H:ℝ)+1) ≤
      log (1+(H:ℝ))/2 + 1 + (h:ℝ)*(4*((h:ℝ)+1)) := by
  let u : ℝ := 4*((h:ℝ)+1)
  let x : ℝ := (Nat.log 2 H:ℝ)+1
  have pu : 0 < u := by unfold u; positivity
  have px : 0 < x := by unfold x; positivity
  have le := log_le_self (div_nonneg px.le pu.le)
  rw [log_div px.ne' pu.ne'] at le
  have mul := mul_le_mul_of_nonneg_left
    (show log x ≤ x/u+u by linarith [log_le_self pu.le]) (Nat.cast_nonneg (α := ℝ) h)
  have short : (h:ℝ)*(x/u) ≤ x/4 := by
    rw [← mul_div_assoc,div_le_iff₀ pu]
    unfold u
    linarith only [px]
  change (h:ℝ) * log x ≤ _ + _ + (h:ℝ)*u
  have len : x ≤ 2 * log (1+(H:ℝ))+1 := add_le_add_left (logNatBound H) 1
  linarith only [mul,short,len]

private theorem physical {h C T H : ℕ} (cp : 0 < C) (tp : 0 < T)
    (fit : H / (C*C*(Nat.log 2 H+1)^h) < T) :
    log (1+(H:ℝ)) ≤ 2 * (log (T:ℝ) + (C:ℝ) + (C:ℝ) + 1 + (h:ℝ)*(4*((h:ℝ)+1))) := by
  have le := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mp fit)
  have bound : 1+(H:ℝ) ≤ (T:ℝ)*((C:ℝ)*C*((Nat.log 2 H:ℝ)+1)^h) := by
    rw [add_comm]
    exact_mod_cast le
  have s := log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at s
  linarith only [s,absorbHeight h H,log_le_self (Nat.cast_nonneg (α:=ℝ) C)]

private theorem confidence {C T d H : ℕ} {β : ℝ} (tp : 0 < T) (dp : 0 < d)
    (bn : 0 ≤ β) (b1 : β ≤ 1)
    (fail : 1 ≤ (2:ℝ)^(C*T)*(d:ℝ)^2*β) :
    log (1+demand H β) ≤ log (T:ℝ) + (1+(C:ℝ)+2*d) := by
  have bp : 0 < β := bn.lt_of_ne (by rintro rfl; simp at fail; linarith)
  have ub := log_le_log (div_pos one_pos bp) ((div_le_iff₀ bp).mpr fail)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at ub
  push_cast at ub
  have le : demand H β ≤ log (1/β) := by
    rw [demand,ite_eq_right bp.ne']
    exact min_le_right _ _
  have l2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have simple : demand H β ≤ (C:ℝ)*T + 2*d := by
    linarith only [le,ub,mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ (C:ℝ)*T),
      log_le_self (Nat.cast_nonneg (α:=ℝ) d)]
  have t1 : (1:ℝ) ≤ T := by exact_mod_cast tp
  have bound : 1+demand H β ≤ (T:ℝ)*(1+(C:ℝ)+2*d) := by
    linarith only [simple,t1,mul_le_mul_of_nonneg_right t1 (Nat.cast_nonneg (α:=ℝ) d)]
  have est := log_le_log (add_pos_of_pos_of_nonneg one_pos (demand_nn H bn b1)) bound
  rw [log_mul (by positivity) (by positivity)] at est
  exact est.trans (add_le_add_right (log_le_self (by positivity)) _)

private theorem demand_cap (H : ℕ) (β : ℝ) : demand H β ≤ H := by
  unfold demand
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem confidenceLower (h C N₀ d : ℕ) (cp : 0 < C) (dp : 0 < d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H B : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 →
      (∀ R : ℕ, 2^R * (d:ℝ)^2 * β < 1 →
        Nat.log 2 (min (H / (C*C*(Nat.log 2 H+1)^h)) (R/C)) ≤ B+2+Nat.log 2 N₀) →
      rate H β ≤ D*(1+(B:ℝ)) := by
  let D : ℝ := 2*(3+(Nat.log 2 N₀:ℝ)+2*C+1+(h:ℝ)*(4*((h:ℝ)+1)))+1+2*d
  refine ⟨D,by unfold D; positivity,?_⟩
  intro H B β bn b1 hyp
  let T := 2^(B+2+Nat.log 2 N₀+1)
  have tp : 0 < T := by unfold T; positivity
  have st : log (T:ℝ) ≤ (B:ℝ)+3+Nat.log 2 N₀ := by
    unfold T
    push_cast
    rw [log_pow]
    push_cast
    have l2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_left l2
      (by positivity : 0 ≤ (B:ℝ)+2+Nat.log 2 N₀+1)]
  have db : 2*(B:ℝ) ≤ D*B := mul_le_mul_of_nonneg_right
    (by unfold D; linarith only [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N₀),
      Nat.cast_nonneg (α:=ℝ) C,Nat.cast_nonneg (α:=ℝ) h,Nat.cast_nonneg (α:=ℝ) d,
      sq_nonneg (h:ℝ)]) (Nat.cast_nonneg _)
  unfold rate
  rcases lt_or_ge ((2:ℝ)^(C*T)*(d:ℝ)^2*β) 1 with good | fail
  · have l := hyp (C*T) good
    rw [Nat.mul_div_cancel_left T cp] at l
    have sm : min (H / (C*C*(Nat.log 2 H+1)^h)) T < T :=
      Nat.lt_pow_of_log_lt (by decide : 1 < 2) (Nat.lt_succ_of_le l)
    have fit := lt_of_not_ge (fun bad => sm.ne (min_eq_right bad))
    have b := (log_le_log (add_pos_of_pos_of_nonneg one_pos (demand_nn H bn b1))
      (add_le_add_right (demand_cap H β) 1)).trans (physical cp tp fit)
    unfold D at *
    linarith only [db,st,b,Nat.cast_nonneg (α:=ℝ) d]
  · have b := confidence tp dp (H:=H) bn b1 fail
    unfold D at *
    linarith only [db,st,b,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N₀),
      Nat.cast_nonneg (α:=ℝ) C,Nat.cast_nonneg (α:=ℝ) h,Nat.cast_nonneg (α:=ℝ) B,
      sq_nonneg (h:ℝ)]

variable {A Q : Type} [Fintype Q]

/-- Lower bound for every finite tape tester. A terminal probe alone suffices. -/
theorem rateLower [Nonempty Q] {p : List A → Q → Q → ℝ} {ε : ℝ} {h C N₀ : ℕ}
    (family : Levels p ε h C N₀) (cp : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H B : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 →
      ∀ {S Ω : Type} [Fintype S] [Fintype Ω] (M : Tester A Q S Ω),
        Reliable p ε β H M → Fintype.card S ≤ 2^B → rate H β ≤ D*(1+(B:ℝ)) := by
  obtain ⟨D,dp,hyp⟩ := confidenceLower h C N₀ (Fintype.card Q) cp Fintype.card_pos
  refine ⟨D,dp,?_⟩
  intro H B β bn b1 S Ω fS fΩ M ok size
  exact hyp H B β bn b1 (fun R budget => minBound family cp M ok R bn budget B size)

open LT.Input LT.Probe LT.Rounding

private theorem exactTape [DecidableEq Q] [Nonempty Q] {P : A → Matrix Q Q ℝ}
    (ok : Stochastic P) {ε β : ℝ} (he : 0 < ε) (bn : 0 ≤ β) (H : ℕ) :
    ∃ M : Tester A Q (Store Q (grid (H+1) ε)) Unit,
      Reliable (table P) ε β H M := by
  obtain ⟨f,step,out,recF,_,good⟩ := singleAt P ok (H+1) he
  have stable : Stable (fun x => f (pre Q x)) := by
    intro x y _ e z
    simp only [pre,List.map_append] at *
    induction z using List.reverseRecOn with
    | nil => simpa using e
    | append_singleton z a ih =>
      simp only [List.map_append,List.map_singleton,← List.append_assoc,recF,ih]
  let M : Tester A Q (Store Q (grid (H+1) ε)) Unit :=
    { μ := fun _ => 1
      nn := fun _ => zero_le_one
      total := by simp
      run := fun _ x => f (pre Q x)
      stable := fun _ => stable
      read := fun _ s i j => out (step s (Sum.inr (i,j))) }
  refine ⟨M,?_⟩
  intro x hx i j
  have acc (u : Unit) : Acc (table P) ε M u x i j := by
    have h := good x i j [] (by simp [hx])
    rw [recF] at h
    exact h
  simp only [bit,acc,not_true_eq_false,ite_false,mul_zero,Finset.sum_const_zero]
  exact bn

def Feasible (p : List A → Q → Q → ℝ) (ε β : ℝ) (H B : ℕ) : Prop :=
  ∃ (S Ω : Type) (_ : Fintype S) (_ : Fintype Ω) (M : Tester A Q S Ω),
    Reliable p ε β H M ∧ Fintype.card S ≤ 2^B

private theorem affineBound (a b r x : ℝ) (hr : 1 ≤ r) (hx : x ≤ a+b*r) :
    1+x ≤ (1+|a|+|b|)*r := by
  linarith only [hx,hr,le_abs_self a, mul_le_mul_of_nonneg_right
    (le_abs_self b) (zero_le_one.trans hr), mul_le_mul_of_nonneg_left hr (abs_nonneg a)]

private theorem exactEstimate (n d H : ℕ) {β : ℝ} (bn : 0 ≤ β) (b1 : β ≤ 1)
    (full : demand H β = H) :
    1 + ((1 + (Nat.log 2 (H+1+1)+1 + (n+1)) * d : ℕ):ℝ) ≤
      (1+|1+(6+(n:ℝ))*d|+|2*(d:ℝ)|)*rate H β := by
  have le : log (1+((H+1+1:ℕ):ℝ)) ≤ 2 + log (1+(H:ℝ)) := by
    have bound : 1+((H+1+1:ℕ):ℝ) ≤ 3*(1+(H:ℝ)) := by push_cast; linarith
    have e := log_le_log (by positivity) bound
    rw [log_mul (by norm_num) (by positivity)] at e
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have s : (Nat.log 2 (H+1+1):ℝ) ≤ 2*rate H β + 4 := by
    rw [rate,full]
    linarith only [le,logNatBound (H+1+1)]
  apply affineBound _ _ _ _ (one_le_rate H bn b1)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) d)]

private theorem sampleEstimate (H B : ℕ) {β : ℝ} (bn : 0 ≤ β) (b1 : β ≤ 1)
    (full : demand H β = log (1/β)) (a d : ℝ)
    (ok : (B:ℝ) < ((a+log (1+log (1/β))) / log 2 + 1)*d) :
    1+(B:ℝ) ≤ (1+|((a-1)/log 2+1)*d|+|d/log 2|)*rate H β := by
  apply affineBound _ _ _ _ (one_le_rate H bn b1)
  rw [rate,full]
  apply ok.le.trans
  exact le_of_eq (by ring)

theorem rateUpper [DecidableEq Q] [Fintype A] [Nonempty Q] {P : A → Matrix Q Q ℝ}
    (ok : Stochastic P) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 →
      ∃ B, Feasible (table P) ε β H B ∧ 1 + (B:ℝ) ≤ D * rate H β := by
  let n := Nat.log 2 (grid 0 ε + 1)
  let d := Fintype.card Q * Fintype.card Q
  let a := log (2 + (log 2+1)/(2*ε^2))
  let e := (Fintype.card Q:ℝ)^2 + 2
  let K := 1+|1+(6+(n:ℝ))*d|+|2*(d:ℝ)|
  let L := 1+|((a-1)/log 2+1)*e|+|e/log 2|
  refine ⟨max K L,lt_of_lt_of_le (by unfold K; positivity : 0 < K) (le_max_left _ _),?_⟩
  intro H β bn b1
  have rp := zero_le_one.trans (one_le_rate H bn b1)
  by_cases full : demand H β = H
  · obtain ⟨M,acc⟩ := exactTape ok he bn H
    refine ⟨1+(Nat.log 2 (H+1+1)+1 + (n+1))*d,
      ⟨_,_,_,_,M,acc,logWidth (Q:=Q) (H+1) he⟩,?_⟩
    exact (exactEstimate n d H bn b1 full).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) rp)
  · have bp := bn.lt_of_ne (by rintro rfl; simp [demand] at full)
    have req : demand H β = log (1/β) := by
      rw [demand,ite_eq_right bp.ne'] at full ⊢
      exact min_eq_right (le_of_not_ge (fun bad => full (min_eq_left bad)))
    obtain ⟨B,Z,fZ,s,sz,goal⟩ := LT.Sampling.Probe.tapeUpper P ok he bp b1
    obtain ⟨Ω,fΩ,M,acc⟩ := goal H
    refine ⟨B,⟨Z,Ω,fZ,fΩ,M,acc,sz⟩,?_⟩
    exact (sampleEstimate H B bn b1 req a e s).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) rp)

theorem uniformRate [DecidableEq Q] [Fintype A] [Nonempty Q] {P : A → Matrix Q Q ℝ}
    {ε : ℝ} {h C N₀ : ℕ} (ok : Stochastic P) (he : 0 < ε)
    (family : Levels (table P) ε h C N₀) (cp : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 →
      (∀ B, Feasible (table P) ε β H B → rate H β ≤ D*(1+(B:ℝ))) ∧
        ∃ B, Feasible (table P) ε β H B ∧ 1 + (B:ℝ) ≤ D * rate H β := by
  obtain ⟨K,kp,lower⟩ := rateLower family cp
  obtain ⟨L,_,upper⟩ := rateUpper ok he
  refine ⟨max K L,kp.trans_le (le_max_left _ _),?_⟩
  intro H β bn b1
  constructor
  · rintro B ⟨S,Ω,fS,fΩ,M,acc,sz⟩
    exact (lower H B β bn b1 M acc sz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · obtain ⟨B,f,e⟩ := upper H β bn b1
    exact ⟨B,f,e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (one_le_rate H bn b1)))⟩

end
end LT.Quant

namespace LT.Quant
open LT.Input
variable {A Q : Type} [Fintype A] [Fintype Q] [Nonempty Q] [DecidableEq Q]
theorem tight (P : A → Matrix Q Q ℝ) (ok : Stochastic P)
    (bad : ¬Sem.RealLeaktight (table P)) {ε : ℝ} (he : 0 < ε)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 →
      (∀ B, Feasible (table P) ε β H B → rate H β ≤ D*(1+(B:ℝ))) ∧
        ∃ B, Feasible (table P) ε β H B ∧ 1 + (B:ℝ) ≤ D * rate H β := by
  obtain ⟨h,C,N₀,cp,fam⟩ := Paths.levelsOfLeak P ok bad tiny
  exact uniformRate ok he fam cp
end LT.Quant
namespace LT.Prof
open Filter Topology LT.Sem LT.Lower
noncomputable section
variable {A Q : Type} {p : Table A Q}
structure Test (A : Type) where
  S : Type
  mon : Monoid S
  fin : Fintype S
  obs : List A → S
  unit : obs [] = 1
  prod : ∀ x y, obs (x ++ y) = obs x * obs y

attribute [instance] Test.mon Test.fin
instance (o : Test A) : TopologicalSpace o.S := ⊥
instance (o : Test A) : DiscreteTopology o.S := ⟨rfl⟩

abbrev E (A : Type) := (o : Test A) → o.S
def emb (w : List A) : E A := fun o => o.obs w
def K (A : Type) := closure (Set.range (emb (A := A)))

theorem inside (w : List A) : emb w ∈ K A := subset_closure ⟨w,rfl⟩

def Extends (p : Table A Q) : Prop :=
  ∃ F : E A → Q → Q → ℝ, ContinuousOn F (K A) ∧ ∀ w i j, F (emb w) i j = (p w i j : ℝ)

def trivialTest (A : Type) : Test A :=
  ⟨Fin 1,inferInstance,inferInstance,fun _ => 1,rfl,fun _ _ => (one_mul _).symm⟩

def combine (r s : Test A) : Test A :=
  ⟨r.S × s.S,inferInstance,inferInstance,fun w => (r.obs w,s.obs w),
    by rw [r.unit,s.unit]; rfl,fun x y => by rw [r.prod,s.prod]; rfl⟩

theorem merge (D : Finset (Test A)) : ∃ o : Test A,
    ∀ x y, o.obs x = o.obs y → ∀ r ∈ D, r.obs x = r.obs y := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨trivialTest A,by simp⟩
  | @insert r D _ ih =>
    obtain ⟨o,ho⟩ := ih
    refine ⟨combine r o,?_⟩
    intro x y eq s hs
    rcases Finset.mem_insert.mp hs with rfl | mem
    · exact congrArg Prod.fst eq
    · exact ho x y (congrArg Prod.snd eq) s mem

theorem back [Fintype Q] (e : Extends p) : FiniteFibres p := by
  classical
  obtain ⟨F,c,h⟩ := e
  have kc : IsCompact (K A) := isClosed_closure.isCompact
  let _ : CompactSpace (K A) := isCompact_iff_compactSpace.mp kc
  let H := (K A).domRestrict F
  have hc : Continuous H := continuousOn_iff_continuous_domRestrict.mp c
  intro t ht
  let D : Set (K A × K A) := {z | ∀ i j, |H z.1 i j - H z.2 i j| < t}
  have op : IsOpen D := by
    unfold D
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    have ij : Continuous (fun x => H x i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hc)
    exact isOpen_lt (((ij.comp continuous_fst).sub (ij.comp continuous_snd)).abs) continuous_const
  let U := fun o : Test A => D ∪ {z : K A × K A | z.1.val o ≠ z.2.val o}
  have uo (o) : IsOpen (U o) := by
    have oc : Continuous (fun x : K A => x.val o) := (continuous_apply o).comp continuous_subtype_val
    exact op.union (isOpen_ne_fun (oc.comp continuous_fst) (oc.comp continuous_snd))
  have cover : Set.univ ⊆ ⋃ o, U o := by
    rintro ⟨x,y⟩ _
    apply Set.mem_iUnion.mpr
    by_cases xy : x = y
    · subst y
      exact ⟨trivialTest A,Or.inl (by change ∀ i j, |H x i j - H x i j| < t; intro i j; simpa using ht)⟩
    · have diff : ∃ o, x.val o ≠ y.val o := by
        by_contra! bad
        exact xy (Subtype.ext (funext bad))
      obtain ⟨o,ne⟩ := diff
      exact ⟨o,Or.inr ne⟩
  obtain ⟨B,hB⟩ := isCompact_univ.elim_finite_subcover U uo cover
  obtain ⟨o,ho⟩ := merge B
  refine ⟨o.S,o.mon,o.fin,o.obs,o.unit,o.prod,?_⟩
  intro x y eq i j
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (hB (Set.mem_univ (⟨emb x,inside x⟩,⟨emb y,inside y⟩)))
  obtain ⟨mem,good⟩ := Set.mem_iUnion.mp hr
  have near := good.resolve_right (fun ne => ne (ho x y eq r mem))
  have here : |F (emb x) i j - F (emb y) i j| < t := near i j
  rwa [h,h] at here

theorem read (o : Test A) (out : o.S → ℝ) : Continuous (fun x : E A => out (x o)) :=
  (continuous_of_discreteTopology (f := out)).comp (continuous_apply o)

theorem approximate (fib : FiniteFibres p) (i j : Q) (t : ℝ) (ht : 0 < t) :
    ∃ g : E A → ℝ, Continuous g ∧ ∀ w, dist (g (emb w)) (p w i j : ℝ) < t := by
  classical
  obtain ⟨S,m,f,h,unit,prod,small⟩ := fib t ht
  let o : Test A := ⟨S,m,f,h,unit,prod⟩
  have pick (q : S) : ∃ x, ∀ y, h y = q → h x = q := by
    by_cases e : ∃ x, h x = q
    · obtain ⟨x,hx⟩ := e
      exact ⟨x,fun _ _ => hx⟩
    · exact ⟨[],fun y hy => False.elim (e ⟨y,hy⟩)⟩
  choose rep reps using pick
  let out := fun q : o.S => (p (rep q) i j : ℝ)
  refine ⟨fun x => out (x o),read o out,?_⟩
  intro w
  rw [Real.dist_eq]
  exact small (rep (h w)) w (reps (h w) w rfl) i j

theorem entry (fib : FiniteFibres p) (i j : Q) :
    ∃ f : E A → ℝ, ContinuousOn f (K A) ∧ ∀ w, f (emb w) = (p w i j : ℝ) := by
  let a := fun k : ℕ => (1:ℝ) / ((k:ℝ)+1)
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G c h using fun k => approximate fib i j (a k) (by unfold a; positivity)
  have bound (m n : ℕ) (x : E A) (hx : x ∈ K A) : dist (G m x) (G n x) ≤ a m + a n := by
    refine closure_minimal (t := {x | dist (G m x) (G n x) ≤ a m + a n})
      ?_ (isClosed_le ((c m).dist (c n)) continuous_const) hx
    rintro _ ⟨w,rfl⟩
    exact (dist_triangle_right _ _ (p w i j : ℝ)).trans (add_le_add (h m w).le (h n w).le)
  have single (x : E A) : ∃ y : ℝ, x ∈ K A → Tendsto (fun k => G k x) atTop (𝓝 y) := by
    by_cases hx : x ∈ K A
    · have hc : CauchySeq (fun k => G k x) := by
        apply Metric.cauchySeq_iff.mpr
        intro t ht
        obtain ⟨n,hn⟩ := eventually_atTop.1 (a0.eventually (gt_mem_nhds (half_pos ht)))
        refine ⟨n,fun k hk l hl => (bound k l x hx).trans_lt ?_⟩
        exact (add_lt_add (hn k hk) (hn l hl)).trans_eq (add_halves t)
      obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose F lim using single
  have uniform : TendstoUniformlyOn G F atTop (K A) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro t ht
    filter_upwards [a0.eventually (gt_mem_nhds ht)] with n hn x hx
    have le : dist (F x) (G n x) ≤ 0 + a n :=
      le_of_tendsto_of_tendsto ((lim x hx).dist tendsto_const_nhds)
        (a0.add tendsto_const_nhds) (Eventually.of_forall (fun m => bound m n x hx))
    rw [zero_add] at le
    exact le.trans_lt hn
  refine ⟨F,uniform.continuousOn (Eventually.frequently
    (Eventually.of_forall (fun n => (c n).continuousOn))),?_⟩
  intro w
  refine tendsto_nhds_unique (lim _ (inside w)) (Metric.tendsto_nhds.mpr ?_)
  intro t ht
  filter_upwards [a0.eventually (gt_mem_nhds ht)] with n hn
  exact (h n w).trans hn

theorem forward (fib : FiniteFibres p) : Extends p := by
  choose f c h using entry fib
  exact ⟨fun x i j => f i j x,continuousOn_pi.mpr (fun i => continuousOn_pi.mpr
    (fun j => c i j)), fun w i j => h i j w⟩

theorem extensionIff [Fintype Q] : Extends p ↔ FiniteFibres p := ⟨back,forward⟩

theorem embMul (x y : List A) : emb (x++y) = emb x * emb y :=
  funext (fun o => o.prod x y)

theorem embOne : emb ([] : List A) = 1 := funext (fun o => o.unit)

theorem mulMem {x y : E A} (hx : x ∈ K A) (hy : y ∈ K A) : x*y ∈ K A := by
  have onWords : Set.MapsTo (fun z : E A × E A => z.1*z.2)
      (Set.range emb ×ˢ Set.range emb) (Set.range emb) := by
    rintro ⟨_,_⟩ ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨u++v,embMul u v⟩
  have c := onWords.closure continuous_mul
  rw [closure_prod_eq] at c
  exact c (x := (x,y)) ⟨hx,hy⟩

theorem agree {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → ℝ}
    (cf : ContinuousOn f (closure s)) (cg : ContinuousOn g (closure s))
    (e : Set.EqOn f g s) : Set.EqOn f g (closure s) := by
  have closed := (cf.prodMk cg).preimage_isClosed_of_isClosed isClosed_closure isClosed_diagonal
  intro x hx
  refine (closure_minimal (s := s) ?_ closed hx).2
  exact fun _ hw => ⟨subset_closure hw,e hw⟩

theorem unique {F G : E A → Q → Q → ℝ}
    (cf : ContinuousOn F (K A)) (cg : ContinuousOn G (K A))
    (e : ∀ w, F (emb w) = G (emb w)) : Set.EqOn F G (K A) := by
  intro x hx
  funext i j
  have cij {H : E A → Q → Q → ℝ} (c : ContinuousOn H (K A)) :
      ContinuousOn (fun x => H x i j) (K A) :=
    continuousOn_pi.mp (continuousOn_pi.mp c i) j
  apply agree (cij cf) (cij cg) _ hx
  rintro _ ⟨w,rfl⟩
  exact congrArg (fun M => M i j) (e w)

theorem image {F : E A → Q → Q → ℝ} (cf : ContinuousOn F (K A)) :
    F '' K A = closure (Set.range (F ∘ emb)) := by
  have kc : IsCompact (K A) := isClosed_closure.isCompact
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (closure_minimal (s := Set.range emb) (fun _ hw => by
      obtain ⟨w,rfl⟩ := hw
      exact ⟨inside w,subset_closure ⟨w,rfl⟩⟩)
      (cf.preimage_isClosed_of_isClosed isClosed_closure isClosed_closure) hx).2
  · apply closure_minimal _ (kc.image_of_continuousOn cf).isClosed
    rintro _ ⟨w,rfl⟩
    exact ⟨emb w,inside w,rfl⟩

theorem multiplicative [Fintype Q] {F : E A → Q → Q → ℝ} (cf : ContinuousOn F (K A))
    (word : ∀ u v i j, F (emb (u++v)) i j = ∑ k, F (emb u) i k * F (emb v) k j)
    {x y : E A} (hx : x ∈ K A) (hy : y ∈ K A) (i j : Q) :
    F (x*y) i j = ∑ k, F x i k * F y k j := by
  let W := Set.range (emb (A := A)) ×ˢ Set.range (emb (A := A))
  have wk : closure W = K A ×ˢ K A := closure_prod_eq
  have ij (i j : Q) : ContinuousOn (fun x => F x i j) (K A) :=
    continuousOn_pi.mp (continuousOn_pi.mp cf i) j
  have left : ContinuousOn (fun z : E A × E A => F (z.1*z.2) i j) (closure W) := by
    rw [wk]
    exact (ij i j).comp continuous_mul.continuousOn (fun _ h => mulMem h.1 h.2)
  have right : ContinuousOn (fun z : E A × E A => ∑ k, F z.1 i k * F z.2 k j) (closure W) := by
    rw [wk]
    apply continuousOn_finsetSum
    intro k _
    have l : ContinuousOn (fun z : E A × E A => F z.1 i k) (K A ×ˢ K A) :=
      (ij i k).comp continuous_fst.continuousOn (fun _ h => h.1)
    have r : ContinuousOn (fun z : E A × E A => F z.2 k j) (K A ×ˢ K A) :=
      (ij k j).comp continuous_snd.continuousOn (fun _ h => h.2)
    exact l.mul r
  refine agree left right ?_ (x := (x,y)) (by rw [wk]; exact ⟨hx,hy⟩)
  rintro ⟨_,_⟩ ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  exact (congrArg (fun z => F z i j) (embMul u v).symm).trans (word u v i j)

open LT.Input
/-- A continuous unital multiplicative extension, surjective onto the
closure of the word matrices. Uniqueness is on K, see 'unique'. -/
def ExtendsHom [Fintype Q] [DecidableEq Q] (p : Table A Q) : Prop :=
  ∃ F : E A → Q → Q → ℝ, ContinuousOn F (K A) ∧ (∀ w i j, F (emb w) i j = (p w i j : ℝ)) ∧
    Matrix.of (F 1) = 1 ∧
    (∀ x ∈ K A, ∀ y ∈ K A, Matrix.of (F (x*y)) = Matrix.of (F x) * Matrix.of (F y)) ∧
    F '' K A = closure (Set.range (fun w i j => (p w i j : ℝ)))

theorem homIff [Fintype Q] [DecidableEq Q] (P : A → Matrix Q Q ℝ) :
    ExtendsHom (table P) ↔ FiniteFibres (table P) := by
  constructor
  · rintro ⟨F,c,h,_⟩
    exact back ⟨F,c,h⟩
  · intro fibres
    obtain ⟨F,c,h⟩ := forward fibres
    refine ⟨F,c,h,?_,?_,?_⟩
    · rw [← embOne]
      ext i j
      simp [h,table,Matrix.one_apply]
    · have word (u v : List A) (i j : Q) :
          F (emb (u++v)) i j = ∑ k, F (emb u) i k * F (emb v) k j := by
        simp only [h,table,List.map_append,List.prod_append,Matrix.mul_apply]
      intro x hx y hy
      ext i j
      rw [Matrix.mul_apply]
      exact multiplicative c word hx hy i j
    · have agree' : F ∘ emb = (fun w i j => (table P w i j : ℝ)) :=
        funext (fun w => funext (fun i => funext (fun j => h w i j)))
      rw [image c,agree']

end
end LT.Prof

namespace LT.Quant
open LT.Probe
noncomputable section

/-- Finite tape machine with a public clock. The run equation prevents history lookups. -/
structure Recorder (A Q S Ω : Type) [Fintype Ω] where
  μ : Ω → ℝ
  nn : ∀ o, 0 ≤ μ o
  total : ∑ o, μ o = 1
  run : Ω → List (Event A Q) → S
  step : Ω → ℕ → S → Event A Q → S
  read : Ω → ℕ → S → ℝ
  snoc : ∀ o x a, run o (x ++ [a]) = step o x.length (run o x) a

variable {A Q S Ω : Type} [Fintype Q] [Fintype Ω] {p : List A → Q → Q → ℝ}
  {ε β : ℝ} {H B : ℕ}

/-- Per-input reliability, including no probe and arbitrary events after the first charge. -/
def LiveReliable (p : List A → Q → Q → ℝ) (ε β : ℝ) (L : ℕ)
    (R : Recorder A Q S Ω) : Prop :=
  (∀ x, x.length ≤ L →
    ∑ o, R.μ o * bit (¬ |R.read o x.length (R.run o (pre Q x))| ≤ ε) ≤ β) ∧
  ∀ x i j z, x.length + 1 + z.length ≤ L →
    ∑ o, R.μ o * bit (¬ |(p (erase x) i j : ℝ)/Fintype.card Q -
      R.read o (x.length + 1 + z.length) (R.run o (pre Q x ++ Sum.inr (i,j) :: z))| ≤ ε) ≤ β

def LiveFeasible (p : List A → Q → Q → ℝ) (ε β : ℝ) (L B : ℕ) : Prop :=
  ∃ (S Ω : Type) (_ : Fintype S) (_ : Fintype Ω) (R : Recorder A Q S Ω),
    LiveReliable p ε β L R ∧ Fintype.card S ≤ 2^B

theorem terminal_of_liveBound (h : LiveFeasible p ε β (H+1) B) : Feasible p ε β H B := by
  obtain ⟨S,Ω,fS,fΩ,R,acc,sz⟩ := h
  have st (o : Ω) : Stable (fun x => R.run o (pre Q x)) := by
    intro x y len eq z
    induction z using List.reverseRecOn with
    | nil => simpa using eq
    | append_singleton z a ih =>
      have lift (u : List (Option A)) :
          R.run o (pre Q (u++[a])) = R.step o u.length (R.run o (pre Q u)) (Sum.inl a) := by
        simp only [pre,List.map_append,List.map_cons,List.map_nil,R.snoc,List.length_map]
      dsimp only at ih ⊢
      rw [← List.append_assoc,← List.append_assoc,lift,lift,ih,List.length_append,List.length_append,len]
  let M : Tester A Q S Ω :=
    { μ := R.μ
      nn := R.nn
      total := R.total
      run := fun o x => R.run o (pre Q x)
      stable := st
      read := fun o s i j => R.read o (H+1) (R.step o H s (Sum.inr (i,j))) }
  refine ⟨S,Ω,fS,fΩ,M,?_,sz⟩
  intro x hx i j
  have b := acc.2 x i j [] (by simp [hx])
  simp only [R.snoc,pre,List.length_map,List.length_nil,Nat.add_zero,hx] at b
  exact b

private def advance (f : List (Option A) → S) (n : ℕ) (s : S) (z : List (Option A)) : S := by
  classical
  exact if e : ∃ x, x.length = n ∧ f x = s then f (e.choose ++ z) else s

private theorem advance_run (f : List (Option A) → S) (st : Stable f) (x z : List (Option A)) :
    advance f x.length (f x) z = f (x ++ z) := by
  have yes : ∃ y, y.length = x.length ∧ f y = f x := ⟨x,rfl,rfl⟩
  unfold advance
  rw [dite_eq_left yes]
  exact st _ _ yes.choose_spec.1 yes.choose_spec.2 z

private abbrev Held (S Q : Type) := S ⊕ (S × Q × Q)

private def closeStep (f : List (Option A) → S) (H n : ℕ) :
    Held S Q → Event A Q → Held S Q
  | .inl s, .inl a => .inl (advance f n s [a])
  | .inl s, .inr ij => .inr (advance f n s (List.replicate (H-n) none),ij)
  | .inr v, _ => .inr v

private def iterate (f : List (Option A) → S) (H : ℕ) (x : List (Event A Q)) : ℕ × Held S Q :=
  x.foldl (fun u a => (u.1+1,closeStep f H u.1 u.2 a)) (0,Sum.inl (f []))

omit [Fintype Q] in
private theorem timeIt (f : List (Option A) → S) (H : ℕ) (x : List (Event A Q)) :
    (iterate f H x).1 = x.length := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    unfold iterate at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,ih]

omit [Fintype Q] in
private theorem stepIt (f : List (Option A) → S) (H : ℕ) (x : List (Event A Q)) (a : Event A Q) :
    (iterate f H (x++[a])).2 = closeStep f H x.length (iterate f H x).2 a := by
  rw [← timeIt f H x]
  simp only [iterate,List.foldl_append,List.foldl_cons,List.foldl_nil]

omit [Fintype Q] in
private theorem goPre (f : List (Option A) → S) (st : Stable f) (H : ℕ) (x : List (Option A)) :
    (iterate f H (pre Q x)).2 = Sum.inl (f x) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    have eq : pre Q (x++[a]) = pre Q x ++ [Sum.inl a] := by simp [pre]
    rw [eq,stepIt,ih,closeStep]
    simp only [pre,List.length_map,advance_run f st]

omit [Fintype Q] in
private theorem goPost (f : List (Option A) → S) (st : Stable f) (H : ℕ) (x : List (Option A))
    (i j : Q) (z : List (Event A Q)) :
    (iterate f H (pre Q x ++ Sum.inr (i,j) :: z)).2 =
      Sum.inr (f (x ++ List.replicate (H-x.length) none),i,j) := by
  induction z using List.reverseRecOn with
  | nil =>
    rw [stepIt,goPre f st,closeStep]
    simp only [pre,List.length_map,advance_run f st]
  | append_singleton z a ih =>
    rw [← List.cons_append,← List.append_assoc,stepIt,ih,closeStep]

private def answer (g : S → Q → Q → ℝ) : Held S Q → ℝ
  | .inl _ => 0
  | .inr (s,i,j) => g s i j

/-- At a charge, complete the prefix to H with padding and retain the resulting state
and pair forever. This costs a fixed cardinality factor, with no clock stored. -/
theorem live_of_terminalBound (he : 0 < ε) (bn : 0 ≤ β)
    (ok : Feasible p ε β H B) :
    LiveFeasible p ε β (H+1) (B + (Nat.log 2 (1+Fintype.card Q*Fintype.card Q)+1)) := by
  obtain ⟨S,Ω,fS,fΩ,M,acc,sz⟩ := ok
  let R : Recorder A Q (Held S Q) Ω :=
    { μ := M.μ
      nn := M.nn
      total := M.total
      run := fun o x => (iterate (M.run o) H x).2
      step := fun o => closeStep (M.run o) H
      read := fun o _ => answer (M.read o)
      snoc := fun o => stepIt (M.run o) H }
  refine ⟨Held S Q,Ω,inferInstance,fΩ,R,⟨?_,?_⟩,?_⟩
  · intro x _
    have zero (o : Ω) : R.read o x.length (R.run o (pre Q x)) = 0 := by
      simp only [R,goPre (M.run o) (M.stable o),answer]
    simp only [zero,abs_zero,bit,he.le,not_true_eq_false,ite_false,mul_zero,Finset.sum_const_zero]
    exact bn
  · intro x i j z hx
    let y := x ++ List.replicate (H-x.length) none
    have ly : y.length = H := by
      simp only [y,List.length_append,List.length_replicate]
      omega
    have nils (n : ℕ) : erase (List.replicate n (none : Option A)) = [] := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [erase,List.replicate_succ,List.filterMap_cons,id_eq] at *
        exact ih
    have eq : erase y = erase x := by
      rw [show y = x ++ List.replicate (H-x.length) none from rfl,erase,List.filterMap_append]
      change _ ++ erase (List.replicate _ _) = _
      rw [nils,List.append_nil]
      rfl
    have cash (o : Ω) : R.read o (x.length+1+z.length)
        (R.run o (pre Q x ++ Sum.inr (i,j) :: z)) = M.read o (M.run o y) i j := by
      simp only [R,goPost (M.run o) (M.stable o),answer,y]
    have ok := acc y ly i j
    simp only [Acc,eq] at ok
    simp only [cash]
    exact ok
  · simp only [Held,Fintype.card_sum,Fintype.card_prod,pow_add]
    rw [show ∀ a b : ℕ, a+a*b = a*(1+b) from fun a b => by ring]
    exact Nat.mul_le_mul sz (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

private theorem rate_succ (H : ℕ) (β : ℝ) (bn : 0 ≤ β) (b1 : β ≤ 1) :
    rate H β ≤ rate (H+1) β ∧ rate (H+1) β ≤ 2*rate H β := by
  have m : demand H β ≤ demand (H+1) β := by
    unfold demand
    split
    · exact_mod_cast Nat.le_succ H
    · exact min_le_min (by exact_mod_cast Nat.le_succ H) le_rfl
  have m' : demand (H+1) β ≤ 1+demand H β := by
    unfold demand
    split
    · push_cast; linarith
    · rcases le_total (H:ℝ) (Real.log (1/β)) with h | h
      · rw [min_eq_left h]
        apply (min_le_left _ _).trans
        push_cast
        linarith
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have h := one_le_rate H bn b1
  have nn : 0 ≤ demand H β := by
    unfold demand
    split
    · positivity
    · rename_i nz
      exact le_min (Nat.cast_nonneg _)
        (Real.log_nonneg ((le_div_iff₀ (bn.lt_of_ne (Ne.symm nz))).mpr (by simpa)))
  constructor
  · exact add_le_add_right (Real.log_le_log (by linarith) (add_le_add_right m 1)) 1
  · have est := Real.log_le_log (show 0 < 1+demand (H+1) β by linarith)
      (show 1+demand (H+1) β ≤ 2*(1+demand H β) by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at est
    unfold rate at *
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The full charged stream includes the query in its horizon.
The conclusion covers every positive stream horizon, including one. -/
theorem uniformLive (he : 0 < ε)
    (bounds : ∃ D : ℝ, 0 < D ∧ ∀ (H : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 →
      (∀ B, Feasible p ε β H B → rate H β ≤ D*(1+(B:ℝ))) ∧
        ∃ B, Feasible p ε β H B ∧ 1 + (B:ℝ) ≤ D * rate H β) :
    ∃ D : ℝ, 0 < D ∧ ∀ (L : ℕ), 0 < L → ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      (∀ B, LiveFeasible p ε β L B → rate L β ≤ D*(1+(B:ℝ))) ∧
        ∃ B, LiveFeasible p ε β L B ∧ 1 + (B:ℝ) ≤ D * rate L β := by
  obtain ⟨D,dp,all⟩ := bounds
  let k := Nat.log 2 (1+Fintype.card Q*Fintype.card Q)+1
  refine ⟨2*D+k,by positivity,?_⟩
  rintro (_|H) pos β bn b1
  · omega
  obtain ⟨lo,hi⟩ := all H β bn b1
  obtain ⟨m,u⟩ := rate_succ H β bn b1
  constructor
  · intro B ok
    have v := lo B (terminal_of_liveBound ok)
    exact u.trans (by
      rw [add_mul]
      linarith only [v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
        (show 0 ≤ 1+(B:ℝ) by positivity)])
  · obtain ⟨B,ok,e⟩ := hi
    refine ⟨B+k,live_of_terminalBound he bn ok,?_⟩
    rw [Nat.cast_add]
    have t := one_le_rate (H+1) bn b1
    linarith only [e,mul_le_mul_of_nonneg_left m dp.le,
      mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonneg dp.le (zero_le_one.trans t)]

end
end LT.Quant

namespace LT.Quant
open Real
noncomputable section

/-- Formulas in exp/log form on the positive integers: H^(-a) and exp(-H^a). -/
def polyFail (a : ℝ) (H : ℕ) := exp (-(a * log H))
def fastFail (a : ℝ) (H : ℕ) := exp (-exp (a * log H))
def onceLog (H : ℕ) := 1 + log H
def twiceLog (H : ℕ) := 1 + log (1+log H)

private theorem of_exp (H : ℕ) (t : ℝ) :
    demand H (exp (-t)) = min (H:ℝ) t := by
  rw [demand,ite_eq_right (exp_pos _).ne',log_div one_ne_zero (exp_pos _).ne',
    log_one,log_exp]
  simp

private theorem simpleScale (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (le : x ≤ (1+c)*y) :
    1+log (1+x) ≤ (1+c) * (1+log (1+y)) := by
  have key := log_le_log (show 0 < 1+x by linarith)
    (show 1+x ≤ (1+c)*(1+y) by linarith)
  rw [log_mul (by positivity) (by positivity)] at key
  linarith only [key, log_le_sub_one_of_pos (by positivity : 0 < 1+c),
    mul_nonneg hc (log_nonneg (show 1 ≤ 1+y by linarith))]

private theorem polyScale (a : ℝ) (ha : 0 < a) (H : ℕ) (ph : 0 < H) :
    0 ≤ polyFail a H ∧ polyFail a H ≤ 1 ∧
    rate H (polyFail a H) ≤ (1+a)*twiceLog H ∧
    twiceLog H ≤ (1+1/a) * rate H (polyFail a H) := by
  have one : (1:ℝ) ≤ H := by exact_mod_cast ph
  have nn := log_nonneg one
  have m := le_min (Nat.cast_nonneg (α:=ℝ) H) (mul_nonneg ha.le nn)
  have l : log H ≤ (1+1/a)*min (H:ℝ) (a*log H) := by
    rcases le_total (H:ℝ) (a*log H) with h | h
    · rw [min_eq_left h]
      exact (log_le_self (Nat.cast_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    · rw [min_eq_right h]
      have e : 1/a*(a*log H) = log H := by field_simp
      linarith only [e,mul_nonneg ha.le nn]
  unfold polyFail
  refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le nn)),?_⟩
  rw [rate,of_exp,twiceLog]
  constructor
  · apply simpleScale _ _ _ m nn ha.le
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) nn)
  · exact simpleScale _ _ _ nn m (by positivity) l

private theorem onceCeiling (H : ℕ) (ph : 0 < H) (d : ℝ) (nn : 0 ≤ d) (small : d ≤ H) :
    1+log (1+d) ≤ 2*onceLog H := by
  have one : (1:ℝ) ≤ H := by exact_mod_cast ph
  have e := log_le_log (show 0 < 1+d by linarith) (show 1+d ≤ 2*H by linarith)
  rw [log_mul (by norm_num) (by positivity)] at e
  unfold onceLog
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_nonneg one]

private theorem fastScale (a : ℝ) (ha : 0 < a) (H : ℕ) (ph : 0 < H) :
    0 ≤ fastFail a H ∧ fastFail a H ≤ 1 ∧
    rate H (fastFail a H) ≤ 2*onceLog H ∧
    onceLog H ≤ (1+1/a) * rate H (fastFail a H) := by
  have one : (1:ℝ) ≤ H := by exact_mod_cast ph
  have nn := log_nonneg one
  have m := le_min (Nat.cast_nonneg (α:=ℝ) H) (exp_pos (a*log H)).le
  unfold fastFail
  refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le),?_⟩
  rw [rate,of_exp]
  refine ⟨onceCeiling H ph _ m (min_le_left _ _),?_⟩
  unfold onceLog
  rcases le_total (H:ℝ) (exp (a*log H)) with h | h
  · rw [min_eq_left h]
    apply le_trans (add_le_add_right (log_le_log (by positivity : 0 < (H:ℝ))
      (le_add_of_nonneg_left zero_le_one)) 1)
    exact le_mul_of_one_le_left (by linarith [log_nonneg (show (1:ℝ) ≤ 1+H by linarith)]) (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h]
    have u := log_le_log (exp_pos (a*log H)) (le_add_of_nonneg_left zero_le_one)
    rw [log_exp] at u
    have e : 1/a*(a*log H) = log H := by field_simp
    linarith only [u,mul_nonneg ha.le nn,e,
      mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1/a),
      (show 0 ≤ 1/a by positivity)]

private theorem exactScale (H : ℕ) (ph : 0 < H) :
    rate H 0 ≤ 2*onceLog H ∧ onceLog H ≤ rate H 0 := by
  rw [rate,demand,ite_eq_left rfl]
  exact ⟨onceCeiling H ph _ (Nat.cast_nonneg _) le_rfl,
    add_le_add_right (log_le_log (by positivity : 0 < (H:ℝ))
      (le_add_of_nonneg_left zero_le_one)) 1⟩

variable {A Q : Type} [Fintype Q] {p : List A → Q → Q → ℝ} {ε : ℝ}

def LiveOrder (p : List A → Q → Q → ℝ) (ε : ℝ) (β scale : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ), 0 < H →
    (∀ B, LiveFeasible p ε (β H) H B → scale H ≤ C*(1+(B:ℝ))) ∧
      ∃ B, LiveFeasible p ε (β H) H B ∧ 1 + (B:ℝ) ≤ C * scale H

def LiveBounds (p : List A → Q → Q → ℝ) (ε : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (L : ℕ), 0 < L → ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
    (∀ B, LiveFeasible p ε β L B → rate L β ≤ D*(1+(B:ℝ))) ∧
      ∃ B, LiveFeasible p ε β L B ∧ 1 + (B:ℝ) ≤ D * rate L β

private theorem transferOrder (bounds : LiveBounds p ε) (β scale : ℕ → ℝ) (c d : ℝ)
    (cp : 0 < c) (dp : 0 < d)
    (est : ∀ H : ℕ, 0 < H → 0 ≤ β H ∧ β H ≤ 1 ∧
      rate H (β H) ≤ c*scale H ∧ scale H ≤ d*rate H (β H)) : LiveOrder p ε β scale := by
  obtain ⟨D,hD,all⟩ := bounds
  refine ⟨D*(c+d),by positivity,?_⟩
  intro H ph
  obtain ⟨bn,b1,u,v⟩ := est H ph
  obtain ⟨lo,hi⟩ := all H ph (β H) bn b1
  constructor
  · intro B ok
    have lower := mul_le_mul_of_nonneg_left (lo B ok) dp.le
    linarith only [lower,v,(show 0 < D*c*(1+(B:ℝ)) by positivity)]
  · obtain ⟨B,ok,e⟩ := hi
    have sp : 0 ≤ scale H := nonneg_of_mul_nonneg_right
      ((zero_le_one.trans (one_le_rate H bn b1)).trans u) cp
    refine ⟨B,ok,?_⟩
    linarith only [e,mul_le_mul_of_nonneg_left u hD.le,mul_nonneg (mul_pos hD dp).le sp]

theorem confidenceTable (bounds : LiveBounds p ε) :
    (∀ b : ℝ, 0 < b → b ≤ 1 → LiveOrder p ε (fun _ => b) (fun _ => 1)) ∧
    (∀ a : ℝ, 0 < a → LiveOrder p ε (polyFail a) twiceLog) ∧
    (∀ a : ℝ, 0 < a → LiveOrder p ε (fastFail a) onceLog) ∧
    LiveOrder p ε (fun _ => 0) onceLog := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b bp b1
    let c := 1 + log (1+log (1/b))
    have nn : 0 ≤ log (1/b) := log_nonneg ((le_div_iff₀ bp).mpr (by simpa))
    have cp : 0 < c := add_pos_of_pos_of_nonneg one_pos (log_nonneg (by linarith))
    apply transferOrder bounds _ _ c 1 cp one_pos
    intro H _
    refine ⟨bp.le,b1,?_,?_⟩
    · have u := le_min (Nat.cast_nonneg (α:=ℝ) H) nn
      simp only [rate,demand,ite_eq_right bp.ne',mul_one,c]
      exact add_le_add_right (log_le_log (by linarith)
        (add_le_add_right (min_le_right _ _) 1)) _
    · rw [one_mul]
      exact one_le_rate H bp.le b1
  · intro a ha
    exact transferOrder bounds _ _ (1+a) (1+1/a) (by positivity) (by positivity) (polyScale a ha)
  · intro a ha
    exact transferOrder bounds _ _ 2 (1+1/a) (by positivity) (by positivity) (fastScale a ha)
  · apply transferOrder bounds _ _ 2 1 (by norm_num) one_pos
    intro H ph
    obtain ⟨u,v⟩ := exactScale H ph
    exact ⟨le_rfl,zero_le_one,u,by simpa using v⟩

end
end LT.Quant

namespace LT.Small
open Graph Lower PowerBridge Sem Input
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}

/-- On at most two states any generated pair whose low relation hits
    every column must have identical supports. -/
private theorem ontoPairs (s : System p qs d) (few : ∀ i j k : Q, i = j ∨ j = k ∨ k = i)
    {l e : Rel Q} (g : Generated p l e) :
    (∀ j, ∃ i, l i j) → ∀ i j, e i j → l i j := by
  induction g with
  | gen => exact fun _ _ _ h => h
  | @mul l e r f a _ ih jh =>
    intro onto i j ij
    have endOnto (y : Q) : ∃ x, r x y := by
      obtain ⟨_,t,_,ty⟩ := onto y
      exact ⟨t,ty⟩
    by_cases all : ∀ j, ∃ i, l i j
    · obtain ⟨k,ik,kj⟩ := ij
      exact ⟨k,ih all i k ik,jh endOnto k j kj⟩
    · obtain ⟨u,iu⟩ := (validGenerated s a).1 i
      obtain ⟨m,v,mv,vj⟩ := onto j
      have h : u = v := by
        by_contra ne
        apply all
        intro t
        rcases few u v t with h | h | h
        · contradiction
        · exact ⟨m,h ▸ mv⟩
        · exact ⟨i,h.symm ▸ iu⟩
      exact ⟨v,h ▸ iu,vj⟩
  | @stabilize l e _ _ _ ih =>
    intro onto i j ij
    refine ⟨ih (fun t => ?_) i j ij,?_⟩
    · obtain ⟨u,ut,_⟩ := onto t
      exact ⟨u,ut⟩
    · obtain ⟨_,_,h⟩ := onto j
      exact h

theorem two (s : System p qs d) (few : ∀ i j k : Q, i = j ∨ j = k ∨ k = i) :
    Leaktight p := by
  intro l e g il _ i j ri rj ij
  have loop (r : Q) (hr : Recurrent l r) : l r r := by
    obtain ⟨t,rt⟩ := (validGenerated s g).1 r
    exact il.transitive rt (hr t rt)
  by_cases eq : i = j
  · subst j
    exact loop i ri
  apply ontoPairs s few g _ i j ij
  intro k
  rcases few i j k with h | h | h
  · contradiction
  · subst k; exact ⟨j,loop j rj⟩
  · subst k; exact ⟨i,loop i ri⟩

private def Final (r : Rel Q) (i : Q) : Prop :=
  ∀ n j, power r n i j → ∃ m, power r m j i

private theorem chain {r : Rel Q} {n m : ℕ} {i j k : Q}
    (h : power r n i j) (g : power r m j k) : power r (n+m) i k := by
  rw [powerAdd]
  exact ⟨j,h,g⟩

private theorem keep {r : Rel Q} {n : ℕ} {i j : Q}
    (h : Final r i) (ij : power r n i j) : Final r j := by
  intro m k jk
  obtain ⟨t,ki⟩ := h _ _ (chain ij jk)
  exact ⟨_,chain ki ij⟩

private theorem foldIdem {r : Rel Q} {k : ℕ} (id : Idempotent (power r k))
    (n : ℕ) : power r ((n+1)*k) = power r k := by
  induction n with
  | zero => rw [Nat.one_mul]
  | succ n ih =>
    rw [Nat.succ_mul, powerAdd, ih]
    exact funext fun i => funext fun j => propext (id i j).symm

private theorem recOfFinal {r : Rel Q} {k : ℕ} (id : Idempotent (power r k))
    {i : Q} (hi : Final r i) : Recurrent (power r k) i := by
  intro j ij
  obtain ⟨n,ji⟩ := hi k j ij
  cases k with
  | zero =>
    change i = j at ij
    exact ij.symm
  | succ k =>
    cases n with
    | zero =>
      change j = i at ji
      subst j
      exact ij
    | succ n =>
      have loop (m : ℕ) : power r (n+1 + m*(k+1+(n+1))) j i := by
        induction m with
        | zero => simpa using ji
        | succ m ih =>
          rw [Nat.succ_mul,←Nat.add_assoc]
          exact chain ih (chain ij ji)
      have h := loop k
      rw [show n+1 + k*(k+1+(n+1)) = (n+k+1)*(k+1) by ring,foldIdem id] at h
      exact h

private theorem finalOfRec {r : Rel Q} (sr : Serial r) {k : ℕ} (pos : 0 < k)
    (id : Idempotent (power r k)) {i : Q} (hi : Recurrent (power r k) i) :
    Final r i := by
  intro n j ij
  have walk (m : ℕ) : ∃ t, power r m j t := by
    induction m with
    | zero => exact ⟨j,rfl⟩
    | succ m ih =>
      obtain ⟨t,jt⟩ := ih
      obtain ⟨z,tz⟩ := sr t
      exact ⟨z,t,jt,tz⟩
  obtain ⟨t,jt⟩ := walk ((n+1)*k-n)
  have h := chain ij jt
  have bound : n+1 ≤ (n+1)*k := by simpa using Nat.mul_le_mul_left (n+1) pos
  rw [show n+((n+1)*k-n) = (n+1)*k by omega,foldIdem id] at h
  exact ⟨_,chain jt (hi _ h)⟩

private theorem unaryPair {r : Rel Q} (s : System p qs d) (sr : Serial r)
    (leaf : ∀ w, w.length ≤ 1 → ∃ n, supp p w = power r n)
    {l e : Rel Q} (g : Generated p l e) :
    ∃ n, e = power r n ∧ (∀ i j, Final r i → e i j → l i j) ∧
      (l = e ∨ ∀ i j, l i j → Final r j) := by
  induction g with
  | gen w short =>
    obtain ⟨n,h⟩ := leaf w short
    exact ⟨n,h,fun _ _ _ a => a,Or.inl rfl⟩
  | @mul l e t f _ b ih jh =>
    obtain ⟨m,rfl,left,lc⟩ := ih
    obtain ⟨n,rfl,right,rc⟩ := jh
    refine ⟨m+n,(powerAdd _ _ _).symm,?_,?_⟩
    · rintro i j hi ⟨k,ik,kj⟩
      exact ⟨k,left i k hi ik,right k j (keep hi ik) kj⟩
    · rcases rc with eq | closed
      · rcases lc with eq' | closed
        · exact Or.inl (by rw [eq',eq])
        right
        rintro i j ⟨k,ik,kj⟩
        exact keep (closed i k ik) ((validGenerated s b).2 k j kj)
      right
      rintro i j ⟨k,_,kj⟩
      exact closed k j kj
  | @stabilize l e a _ ie ih =>
    obtain ⟨n,rfl,left,lc⟩ := ih
    refine ⟨n,rfl,?_,?_⟩
    · intro i j hi ij
      have hj := keep hi ij
      refine ⟨left i j hi ij,?_⟩
      intro k jk
      have edge := (validGenerated s a).2 j k jk
      exact left k j (keep hj edge) (recOfFinal ie hj k edge)
    · rcases lc with eq | closed
      · subst l
        cases n with
        | zero =>
          left
          funext i j
          apply propext
          exact ⟨fun h => h.1,fun h => ⟨h, fun _ a => Eq.symm a⟩⟩
        | succ n =>
          exact Or.inr fun _ _ h => finalOfRec sr (Nat.succ_pos n) ie h.2
      exact Or.inr fun i j ij => closed i j ij.1

theorem unary (s : System p qs d) (r : Rel Q) (sr : Serial r)
    (leaf : ∀ w, w.length ≤ 1 → ∃ n, supp p w = power r n) : Leaktight p := by
  intro l e g _ _ i j hi _ ij
  obtain ⟨_,_,edges,eq|closed⟩ := unaryPair s sr leaf g
  · rw [eq]; exact ij
  obtain ⟨k,ik⟩ := (validGenerated s g).1 i
  exact edges i j (closed k i (hi k ik)) ij

variable [Fintype A] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : A → Matrix Q Q ℝ)

theorem oneLetter (sto : Stochastic P) (a : A) (one : ∀ b : A, b = a) :
    RealLeaktight (table P) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  apply semantic_iff_real.mp
  apply toSemantic s
  let r := supp (table P) [a]
  have sr := (validGenerated s (Generated.gen [a] (by simp))).1
  apply unary s r sr
  intro w short
  cases w with
  | nil =>
    refine ⟨0,?_⟩
    funext i j
    apply propext
    by_cases eq : i = j <;> simp [supp,table,power,eq]
  | cons b w =>
    have emp : w = [] := by simpa using short
    rw [one b,emp]
    exact ⟨1,(Adapter.leftRel r).symm⟩

theorem atMostOne (sto : Stochastic P) (size : Fintype.card A ≤ 1) :
    RealLeaktight (table P) := by
  have sub : Subsingleton A := by
    constructor
    intro a b
    by_contra h
    classical
    have card : ({a,b} : Finset A).card = 2 := by simp [h]
    have le := Finset.card_le_univ ({a,b} : Finset A)
    omega
  cases isEmpty_or_nonempty A with
  | inr h => exact oneLetter P sto (Classical.choice h) (fun b => sub.elim b _)
  | inl h =>
    obtain ⟨_,⟨s⟩⟩ := supplies P sto
    apply semantic_iff_real.mp
    apply toSemantic s
    apply unary s Eq (fun i => ⟨i,rfl⟩)
    intro w _
    cases w with
    | nil =>
      refine ⟨0,?_⟩
      funext i j
      apply propext
      by_cases eq : i = j <;> simp [supp,table,power,eq]
    | cons b w => exact False.elim (h.false b)

theorem smallStates (sto : Stochastic P) (size : Fintype.card Q ≤ 2) :
    RealLeaktight (table P) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  apply semantic_iff_real.mp
  apply toSemantic s
  apply two s
  intro i j k
  by_contra! h
  have card : ({i,j,k} : Finset Q).card = 3 := by
    simp [h.1,h.2.1,Ne.symm h.2.2]
  have sub := Finset.card_le_univ ({i,j,k} : Finset Q)
  omega

end LT.Small

namespace LT.Quant
open LT.Input LT.Graph LT.Paths
variable {A Q : Type} [Fintype A] [Fintype Q] [Nonempty Q] [DecidableEq Q]
  (P : A → Matrix Q Q ℝ) (ok : Stochastic P) {ε : ℝ}

theorem logDivision (C H h : ℕ) (cp : 0 < C) :
    Nat.log 2 H ≤ Nat.log 2 (H/(C*C*(Nat.log 2 H+1)^h)) +
      1 + 2*(Nat.log 2 C+1) + h*(Nat.log 2 (Nat.log 2 H+1)+1) := by
  let L := Nat.log 2 H + 1
  let D := C*C*L^h
  have dp : 0 < D := by unfold D L; positivity
  have hi : H < (H/D + 1)*D := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (H/D)]
    have m := Nat.div_add_mod H D
    have r := Nat.mod_lt H dp
    omega
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H/D)
  have c := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have p := hi.le.trans (Nat.mul_le_mul (Nat.succ_le_of_lt a)
    (Nat.mul_le_mul (Nat.mul_le_mul c.le c.le) (Nat.pow_le_pow_left t.le h)))
  rw [← pow_add,← pow_mul,← pow_add,← pow_add] at p
  have z := Nat.log_monotone (b:=2) p
  rw [Nat.log_pow (by decide : 1 < 2)] at z
  change Nat.log 2 H ≤ Nat.log 2 (H/D) + 1 + 2*(Nat.log 2 C+1) + h*(Nat.log 2 L+1)
  rw [Nat.mul_comm h, two_mul]
  simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using z

include ok in
theorem exactLiveLower {l e : Rel Q} {h : ℕ} (d : Depth (table P) h l e)
    (il : Idempotent l) (ie : Idempotent e) (bad : ¬NoLeak l e)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ K : ℕ, ∀ H B, LiveFeasible (table P) ε 0 (H+1) B →
      Nat.log 2 H ≤ B + h * Nat.log 2 (Nat.log 2 H+1) + K := by
  obtain ⟨C,N,cp,f⟩ := levelsOfDepth P ok d il ie bad tiny
  refine ⟨2 + Nat.log 2 N + 1 + 2*(Nat.log 2 C+1) + h,?_⟩
  intro H B hh
  obtain ⟨S,Ω,fS,fΩ,M,re,sz⟩ := terminal_of_liveBound hh
  have r := exactBound f cp M re B sz
  have b := logDivision C H h cp
  rw [Nat.mul_add h, Nat.mul_one] at b
  omega

include ok in
theorem liveTight (bad : ¬Sem.RealLeaktight (table P)) (he : 0 < ε)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    LiveBounds (table P) ε := uniformLive he (tight P ok bad he tiny)

include ok in
theorem regimes (bad : ¬Sem.RealLeaktight (table P)) (he : 0 < ε)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    (∀ b : ℝ, 0 < b → b ≤ 1 → LiveOrder (table P) ε (fun _ => b) (fun _ => 1)) ∧
    (∀ a : ℝ, 0 < a → LiveOrder (table P) ε (polyFail a) twiceLog) ∧
    (∀ a : ℝ, 0 < a → LiveOrder (table P) ε (fastFail a) onceLog) ∧
    LiveOrder (table P) ε (fun _ => 0) onceLog :=
  confidenceTable (liveTight P ok bad he tiny)

include ok in
theorem profinite : Prof.ExtendsHom (table P) ↔ Sem.RealLeaktight (table P) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P ok
  exact (Prof.homIff P).trans (Sem.fibresLeaktight s)
end LT.Quant

namespace LT.Quant
open LT.Probe
noncomputable section

/-- Probability of events on an arbitrary tape type. Only finite additivity is used. -/
structure TapeLaw (Ω : Type) where
  mass : (Ω → Prop) → ℝ
  nn : ∀ a, 0 ≤ mass a
  total : mass (fun _ => True) = 1
  empty : mass (fun _ => False) = 0
  add : ∀ a b, (∀ o, a o → b o → False) →
    mass (fun o => a o ∨ b o) = mass a + mass b

variable {I Ω A Q S : Type}

private theorem massPartition [Fintype I] (μ : TapeLaw Ω) (f : Ω → I) (a : Ω → Prop) :
    μ.mass a = ∑ i, μ.mass (fun o => a o ∧ f o = i) := by
  classical
  have aux (s : Finset I) :
      μ.mass (fun o => a o ∧ f o ∈ s) = ∑ i ∈ s, μ.mass (fun o => a o ∧ f o = i) := by
    induction s using Finset.induction_on with
    | empty => simpa using μ.empty
    | @insert i s fresh ih =>
      have eq : (fun o => a o ∧ f o ∈ insert i s) =
          fun o => (a o ∧ f o = i) ∨ (a o ∧ f o ∈ s) := by
        funext o
        simp only [Finset.mem_insert,and_or_left]
      rw [eq,μ.add _ _ (by
        intro o e h
        exact fresh (e.2 ▸ h.2)),ih,Finset.sum_insert fresh]
  simpa using aux Finset.univ

/-- Compress possibly infinite random tapes by the vector of test outcomes.
Retain only attained signatures and choose a real tape in each fiber. -/
theorem finiteSignatures [Finite I] (μ : TapeLaw Ω) (bad : I → Ω → Prop) :
    ∃ (T : Type) (_ : Fintype T) (w : T → ℝ) (rep : T → Ω),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t = 1) ∧
      ∀ i, ∑ t, w t * bit (bad i (rep t)) = μ.mass (bad i) := by
  classical
  let sig : Ω → I → Prop := fun o i => bad i o
  let T := Set.range sig
  let f : Ω → T := Set.rangeFactorization sig
  let : Fintype T := Fintype.ofFinite T
  have onto : Function.Surjective f := Set.rangeFactorization_surjective
  let rep := Function.surjInv onto
  let w (t : T) := μ.mass (fun o => f o = t)
  refine ⟨T,inferInstance,w,rep,fun t => μ.nn _,?_,?_⟩
  · have eq := massPartition μ f (fun _ => True)
    rw [μ.total] at eq
    simpa [w] using eq.symm
  · intro i
    rw [massPartition μ f]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have fixed (o : Ω) (h : f o = t) : bad i o = bad i (rep t) := by
      have r : f (rep t) = t := Function.surjInv_eq onto t
      exact congrFun (congrArg Subtype.val (h.trans r.symm)) i
    by_cases ht : bad i (rep t)
    · have eq : (fun o => bad i o ∧ f o = t) = fun o => f o = t := by
        funext o
        exact propext ⟨And.right,fun h => ⟨(fixed o h).mpr ht,h⟩⟩
      simp [eq,w,bit,ht]
    · have eq : (fun o => bad i o ∧ f o = t) = fun _ => False := by
        funext o
        exact propext ⟨fun h => ht ((fixed o h.2).mp h.1),False.elim⟩
      simp [eq,μ.empty,bit,ht]

private abbrev Short (A : Type) (H : ℕ) := {x : List A // x.length ≤ H}

private theorem shortFinite (A : Type) [Finite A] (H : ℕ) : Finite (Short A H) := by
  let vec : Short A H → Σ n : Fin (H+1), Fin n.val → A :=
    fun x => ⟨⟨x.val.length,Nat.lt_succ_of_le x.property⟩,x.val.get⟩
  let toList : (Σ n : Fin (H+1), Fin n.val → A) → List A := fun t => List.ofFn t.2
  apply Finite.of_injective vec
  intro x y eq
  apply Subtype.ext
  simpa [toList,vec,List.ofFn_get] using congrArg toList eq

/-- The tape and its space may be infinite. The charged stream has a public clock. -/
structure GeneralRecorder (A Q S Ω : Type) where
  law : TapeLaw Ω
  run : Ω → List (Event A Q) → S
  step : Ω → ℕ → S → Event A Q → S
  read : Ω → ℕ → S → ℝ
  snoc : ∀ o x a, run o (x ++ [a]) = step o x.length (run o x) a

variable [Fintype Q] {p : List A → Q → Q → ℝ} {ε β : ℝ} {H B : ℕ}

def GeneralReliable (p : List A → Q → Q → ℝ) (ε β : ℝ) (H : ℕ)
    (R : GeneralRecorder A Q S Ω) : Prop :=
  (∀ x, x.length ≤ H →
    R.law.mass (fun o => ¬ |R.read o x.length (R.run o (pre Q x))| ≤ ε) ≤ β) ∧
  ∀ x i j z, x.length + 1 + z.length ≤ H →
    R.law.mass (fun o => ¬ |(p (erase x) i j : ℝ)/Fintype.card Q -
      R.read o (x.length + 1 + z.length) (R.run o (pre Q x ++ Sum.inr (i,j) :: z))| ≤ ε) ≤ β

/-- Every test needed at this horizon has exactly the same failure mass.
The records, step rule, and time indices on each representative tape do not change. -/
theorem reduceTape [Finite A] (R : GeneralRecorder A Q S Ω)
    (ok : GeneralReliable p ε β H R) :
    ∃ (T : Type) (_ : Fintype T) (M : Recorder A Q S T) (rep : T → Ω),
      M.run = (fun t => R.run (rep t)) ∧ M.step = (fun t => R.step (rep t)) ∧
      M.read = (fun t => R.read (rep t)) ∧ LiveReliable p ε β H M := by
  let X := Short (Option A) H
  let Z := Short (Event A Q) H
  let I := X ⊕ (X × Q × Q × Z)
  let : Finite X := shortFinite _ H
  let : Finite Z := shortFinite _ H
  let bad : I → Ω → Prop
    | .inl x, o => ¬ |R.read o x.val.length (R.run o (pre Q x.val))| ≤ ε
    | .inr (x,i,j,z), o => ¬ |(p (erase x.val) i j : ℝ)/Fintype.card Q -
        R.read o (x.val.length+1+z.val.length)
          (R.run o (pre Q x.val ++ Sum.inr (i,j) :: z.val))| ≤ ε
  obtain ⟨T,fT,w,rep,nn,total,eq⟩ := finiteSignatures R.law bad
  let M : Recorder A Q S T :=
    { μ := w
      nn := nn
      total := total
      run := fun t => R.run (rep t)
      step := fun t => R.step (rep t)
      read := fun t => R.read (rep t)
      snoc := fun t => R.snoc (rep t) }
  refine ⟨T,fT,M,rep,rfl,rfl,rfl,?_,?_⟩
  · intro x hx
    exact (eq (.inl ⟨x,hx⟩)).trans_le (ok.1 x hx)
  · intro x i j z hx
    exact (eq (.inr (⟨x,by omega⟩,i,j,⟨z,by omega⟩))).trans_le (ok.2 x i j z hx)

theorem generalToLive [Finite A] [Fintype S] (R : GeneralRecorder A Q S Ω)
    (ok : GeneralReliable p ε β H R) (size : Fintype.card S ≤ 2^B) :
    LiveFeasible p ε β H B := by
  obtain ⟨T,fin,M,_,_,_,_,acc⟩ := reduceTape R ok
  exact ⟨S,T,inferInstance,fin,M,acc,size⟩

end
end LT.Quant

namespace LT.Quant
open LT.Probe LT.Input
variable {A Q : Type} [Fintype Q] {ε : ℝ}
  {p : List A → Q → Q → ℝ}

theorem singleFeasible (s : SingleCharge p ε) :
    ∃ B, ∀ (H : ℕ) (β : ℝ), 0 ≤ β → LiveFeasible p ε β H B := by
  obtain ⟨S,⟨fs⟩,F⟩ := s
  refine ⟨Nat.log 2 (Fintype.card S)+1,?_⟩
  intro H β bn
  obtain ⟨run,step,read,law,free,paid⟩ := F H
  let R : Recorder A Q S Unit :=
    { μ := fun _ => 1
      nn := fun _ => zero_le_one
      total := by simp
      run := fun _ => run
      step := fun _ => step
      read := fun _ => read
      snoc := fun _ => law }
  refine ⟨S,Unit,fs,inferInstance,R,?_,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le⟩
  constructor
  · intro x hx; simpa [R,bit,free x hx] using bn
  · intro x i j z hx; simpa [R,bit,paid x i j z hx] using bn

theorem safeMemory [Fintype A] [Nonempty Q] [DecidableEq Q] (P : A → Matrix Q Q ℝ)
    (ok : Stochastic P) (safe : Sem.RealLeaktight (table P)) (he : 0 < ε) :
    ∃ B, ∀ (H : ℕ) (β : ℝ), 0 ≤ β → LiveFeasible (table P) ε β H B := by
  obtain ⟨_,⟨s⟩⟩ := supplies P ok
  exact singleFeasible (single_of_matrix s ((Sem.realMatrixIff s).mpr safe) he)

/-- The least attainable number of bits is exhibited without fixing the state
space, the tape type or the clock-dependent transition rule. -/
theorem leastCost [Fintype A] [Nonempty Q] [DecidableEq Q] (P : A → Matrix Q Q ℝ)
    (ok : Stochastic P) (bad : ¬Sem.RealLeaktight (table P)) (he : 0 < ε)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ H : ℕ, 0 < H → ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      ∃ B, IsLeast {b | LiveFeasible (table P) ε β H b} B ∧
        rate H β ≤ D*(1+(B:ℝ)) ∧ 1+(B:ℝ) ≤ D*rate H β := by
  classical
  obtain ⟨D,dp,both⟩ := liveTight P ok bad he tiny
  refine ⟨D,dp,?_⟩
  intro H hp β bn b1
  obtain ⟨lo,B,b,u⟩ := both H hp β bn b1
  have h : ∃ n, LiveFeasible (table P) ε β H n := ⟨_,b⟩
  have f := Nat.find_spec h
  exact ⟨Nat.find h,⟨f,fun _ m => Nat.find_min' h m⟩,lo _ f,
    le_trans (by gcongr; exact Nat.find_min' h b) u⟩

end LT.Quant

namespace LT.Paths
open LT.QSpec
variable {A Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]

/-- Arbitrarily high inverse-polynomial row precision costs the same log exponent. -/
theorem sweepAccuracy {P : A → Matrix Q Q ℝ} {h : ℕ} {M : ℕ → Matrix Q Q ℝ}
    (sw : Sweep P h M) (L p : ℕ) :
    ∃ C, ∀ N : ℕ, 0 < N → ∀ k ≤ L*(Nat.log 2 N+1),
      ∃ w : List A, w.length ≤ C*(Nat.log 2 N+1)^h ∧
        ∀ i, ∑ j, |(w.map P).prod i j - M k i j| ≤ 1/(N:ℝ)^p := by
  let d := (Fintype.card Q:ℝ)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨t,tp,r⟩ := factor ((1/2)^p) (by positivity) d dp
  obtain ⟨C,c⟩ := sw.2 L t tp
  refine ⟨C,?_⟩
  intro N np k kl
  let n := Nat.log 2 N + 1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨w,len,a⟩ := c n hn k kl
  refine ⟨w,len,fun i => (sumNear a i).trans ?_⟩
  have hN : (N:ℝ) ≤ 2^n := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ d*n*t^n := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right dp.le one) (by positivity)
    _ ≤ ((1/2)^p)^n := r n hn
    _ = 1 / (2^n:ℝ)^p := by rw [← pow_mul, Nat.mul_comm, pow_mul,div_pow,one_pow,div_pow,one_pow]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hN _)
end LT.Paths

namespace LT.Paths
open LT.QSpec LT.Graph Filter Topology LT.Input LT.Lower LT.Inv LT.Sem
noncomputable section
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

def Settled (l : Rel Q) (Z : Matrix Q Q ℝ) : Prop :=
  Rows Z ∧ (∀ i j, Sharp l i j ↔ 0 < Z i j) ∧
    ∀ i j, Recurrent l i → l i j → Z i j = Z j j

theorem settled (Y : Matrix Q Q ℝ) (hy : Rows Y)
    (l : Rel Q) (il : Idempotent l) (ey : ∀ i j, l i j ↔ 0 < Y i j) :
    ∃ Z, Settled l Z ∧ ∀ i j, Tendsto (fun n : ℕ => (Y^n) i j) atTop (𝓝 (Z i j)) := by
  obtain ⟨Z,C,r,hz,ez,_,rp,rl,err⟩ := powerLimit Y hy l il ey
  have conv (i j : Q) : Tendsto (fun n : ℕ => (Y^n) i j) atTop (𝓝 (Z i j)) := by
    have dec := (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le rl).const_mul C
    rw [mul_zero] at dec
    apply Metric.tendsto_nhds.mpr
    intro t ht
    obtain ⟨N,hN⟩ := eventually_atTop.mp (dec.eventually (gt_mem_nhds ht))
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    rw [Real.dist_eq,show n = (n-1)+1 by omega]
    exact (err (n-1) i j).trans_lt (hN (n-1) (by omega))
  refine ⟨Z,⟨hz,ez,?_⟩,conv⟩
  intro i j hi ij
  obtain ⟨b,hb,b1,small⟩ := finiteFloor
    (fun t : Q × Q => Y t.1 t.2) Finset.univ.toList
  have th (i j : Q) (h : l i j) : b ≤ Y i j := small (i,j) (by simp) ((ey i j).mp h)
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-b)
    (by linarith : 1-b < 1)
  have ii := selfEdge il (posSerial hy ey) hi
  apply le_antisymm
  · exact sub_nonpos.mp (le_of_tendsto_of_tendsto ((conv i j).sub (conv j j)) dec
      (Eventually.of_forall fun n => closedDiff hy il ey th hi j n i j ii ij))
  · exact sub_nonpos.mp (le_of_tendsto_of_tendsto ((conv j j).sub (conv i j)) dec
      (Eventually.of_forall fun n => closedDiff hy il ey th hi j n j i ij ii))

/- One diagonal carries at least 1/d of the missing unit of mass. -/
omit [DecidableEq Q] in
theorem lostDiagonal {Z W : Matrix Q Q ℝ} {l e : Rel Q} (hz : Settled l Z)
    (hw : Settled e W) (il : Idempotent l) (ie : Idempotent e)
    (sub : ∀ i j, l i j → e i j) {r q : Q}
    (hr : Recurrent l r) (hq : Recurrent l q) (rq : ¬ l r q) (leak : e r q) :
    ∃ i, 1/(Fintype.card Q : ℝ) ≤ Z i i - W i i := by
  classical
  by_contra! bad
  let t := if Recurrent e r then r else q
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have cell (i : Q) : Z r i + Z q i < W t i + 1/(Fintype.card Q : ℝ) := by
    have cover (h : l r i ∨ l q i) : W i i ≤ W t i := by
      by_cases pos : 0 < W i i
      · have hi := ((hw.2.1 i i).mpr pos).2
        have ti : Recurrent e t ∧ e t i := by
          by_cases er : Recurrent e r
          · rw [show t = r from ite_eq_left er]
            refine ⟨er,?_⟩
            exact h.elim (sub _ _) (fun qi => ie.transitive leak (sub _ _ qi))
          · rw [show t = q from ite_eq_right er]
            rcases h with ri | qi
            · exact (er (recDown ie hi (sub _ _ (hr _ ri)))).elim
            · exact ⟨recDown ie hi (sub _ _ (hq _ qi)),sub _ _ qi⟩
        exact (hw.2.2 t i ti.1 ti.2).ge
      · exact (not_lt.mp pos).trans (hw.1.1 _ _)
    by_cases ri : 0 < Z r i
    · have a := ((hz.2.1 r i).mpr ri).1
      have zero : Z q i ≤ 0 := le_of_not_gt (fun qi =>
        rq (il.transitive a (hq _ ((hz.2.1 q i).mpr qi).1)))
      linarith only [bad i,hz.2.2 r i hr a,cover (.inl a),zero]
    by_cases qi : 0 < Z q i
    · have a := ((hz.2.1 q i).mpr qi).1
      linarith only [bad i,hz.2.2 q i hq a,cover (.inr a),not_lt.mp ri]
    linarith only [not_lt.mp ri,not_lt.mp qi,hw.1.1 t i,one_div_pos.mpr hd]
  have total := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => cell i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hz.1.2,hz.1.2,hw.1.2,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hd.ne'] at total
  exact lt_irrefl _ total

end
end LT.Paths

namespace LT.Paths
open LT.Graph
open scoped Classical
noncomputable section
variable {Q : Type} [Fintype Q]

def classes (l : Rel Q) : Finset (Q → Prop) :=
  (Finset.univ.filter (Recurrent l)).image l

omit [Fintype Q] in
theorem sameClass {l : Rel Q} (il : Idempotent l) {i j : Q}
    (hi : Recurrent l i) (ij : l i j) : l j = l i :=
  funext fun _ => propext ⟨fun jk => il.transitive ij jk,
    fun ik => il.transitive (hi j ij) ik⟩

theorem settledSerial {Z : Matrix Q Q ℝ} {l : Rel Q} (hz : Settled l Z) : Serial l := by
  intro i
  obtain ⟨j,hj⟩ := posSerial hz.1 hz.2.1 i
  exact ⟨j,hj.1⟩

theorem traceClasses {Z : Matrix Q Q ℝ} {l : Rel Q} (hz : Settled l Z)
    (il : Idempotent l) : Matrix.trace Z = ((classes l).card : ℝ) := by
  let R := Finset.univ.filter (Recurrent l)
  have mem (i : Q) : i ∈ R ↔ Recurrent l i := by simp [R]
  have all : ∀ i ∈ R, l i ∈ classes l := fun i hi => Finset.mem_image_of_mem l hi
  change ∑ i, Z i i = _
  calc
    _ = ∑ i ∈ R, Z i i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ absent
      exact le_antisymm (le_of_not_gt (fun h =>
        absent ((mem i).mpr ((hz.2.1 i i).mpr h).2))) (hz.1.1 i i)
    _ = ∑ B ∈ classes l, ∑ i ∈ R with l i = B, Z i i :=
      (Finset.sum_fiberwise_of_maps_to all (fun i => Z i i)).symm
    _ = ∑ _B ∈ classes l, (1:ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro B hB
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hB
      have recR := (mem r).mp hr
      rw [← hz.1.2 r]
      trans ∑ i ∈ R with l i = l r, Z r i
      · refine Finset.sum_congr rfl ?_
        intro i hi
        obtain ⟨hi,eq⟩ := Finset.mem_filter.mp hi
        have ii := selfEdge il (settledSerial hz) ((mem i).mp hi)
        exact (hz.2.2 r i recR (by rw [← eq]; exact ii)).symm
      · apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ absent
        apply le_antisymm _ (hz.1.1 _ _)
        apply le_of_not_gt
        intro pos
        have h := (hz.2.1 r i).mpr pos
        exact absent (Finset.mem_filter.mpr ⟨(mem i).mpr h.2,sameClass il recR h.1⟩)
    _ = _ := by simp

theorem moreClasses {Z : Matrix Q Q ℝ} {l e : Rel Q} (hz : Settled l Z)
    (il : Idempotent l) (ie : Idempotent e) (sub : ∀ i j, l i j → e i j)
    {r q : Q} (hr : Recurrent l r) (hq : Recurrent l q)
    (rq : ¬ l r q) (leak : e r q) :
    (classes e).card < (classes l).card := by
  have hit (i : Q) : ∃ j, e i j ∧ Recurrent l j ∧ l j ≠ l r := by
    obtain ⟨j,hj⟩ := posSerial hz.1 hz.2.1 i
    by_cases eq : l j = l r
    · have jr : l j r := by rw [eq]; exact selfEdge il (settledSerial hz) hr
      refine ⟨q,ie.transitive (sub i r (il.transitive hj.1 jr)) leak,hq,?_⟩
      intro bad
      exact rq (by rw [← bad]; exact selfEdge il (settledSerial hz) hq)
    · exact ⟨j,sub _ _ hj.1,hj.2,eq⟩
  let D := (classes l).erase (l r)
  let f := fun B : Q → Prop => fun k => ∃ a, B a ∧ e a k
  have cover : classes e ⊆ D.image f := by
    intro B hB
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
    have recI := (Finset.mem_filter.mp hi).2
    obtain ⟨j,ij,rj,diff⟩ := hit i
    refine Finset.mem_image.mpr ⟨l j,Finset.mem_erase.mpr ⟨diff,Finset.mem_image_of_mem l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rj⟩)⟩,?_⟩
    funext k
    apply propext
    constructor
    · rintro ⟨a,ja,ak⟩
      exact ie.transitive ij (ie.transitive (sub _ _ ja) ak)
    · intro ik
      exact ⟨j,selfEdge il (settledSerial hz) rj,ie.transitive (recI _ ij) ik⟩
  exact lt_of_le_of_lt ((Finset.card_le_card cover).trans Finset.card_image_le)
    (Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)))

theorem traceJump {Z W : Matrix Q Q ℝ} {l e : Rel Q} (hz : Settled l Z) (hw : Settled e W)
    (il : Idempotent l) (ie : Idempotent e) (sub : ∀ i j, l i j → e i j)
    {r q : Q} (hr : Recurrent l r) (hq : Recurrent l q)
    (rq : ¬ l r q) (leak : e r q) : Matrix.trace W + 1 ≤ Matrix.trace Z := by
  rw [traceClasses hz il,traceClasses hw ie]
  exact_mod_cast Nat.succ_le_of_lt (moreClasses hz il ie sub hr hq rq leak)

end
end LT.Paths

namespace LT.Paths
open LT.QSpec LT.Graph Filter Topology LT.Input LT.Lower LT.Inv LT.Sem
noncomputable section
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- The same pair of words witnesses a trace drop and a fixed diagonal drop. -/
theorem traceWindow (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (bad : ¬ RealLeaktight (table P)) :
    ∃ (i : Q) (a : ℝ), 1 / (Fintype.card Q : ℝ) ≤ a ∧ a ≤ 1 ∧
      ∀ (M : Machine A) (δ : ℝ), 0 < δ →
        ∃ u v, M.run u = M.run v ∧
          1 - 2 * δ < (∑ j, table P u j j) - (∑ j, table P v j j) ∧
          a - δ < table P u i i ∧
          table P v i i < a - 1 / (Fintype.card Q : ℝ) + δ := by
  classical
  unfold RealLeaktight at bad
  push Not at bad
  obtain ⟨w,idems,Y,conv,il,r,q,hr,hq,rq,edge⟩ := bad
  let l := fun i j => 0 < Y i j
  let e := fun n => supp (table P) (w n)
  let X := fun n => ((w n).map P).prod
  have hX (n : ℕ) : Rows (X n) :=
    ⟨fun i => (row P sto (w n) i).1,fun i => (row P sto (w n) i).2⟩
  have cv (i j : Q) : Tendsto (fun n => X n i j) atTop (𝓝 (Y i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv i) j
  have hy : Rows (Matrix.of Y) := by
    refine ⟨fun i j => ge_of_tendsto (cv i j) (Eventually.of_forall (fun n => (hX n).1 i j)),?_⟩
    intro i
    have u : Tendsto (fun n => ∑ j, X n i j) atTop (𝓝 (∑ j, Y i j)) :=
      tendsto_finsetSum _ (fun j _ => cv i j)
    simp only [fun n => (hX n).2 i] at u
    exact tendsto_nhds_unique u tendsto_const_nhds
  obtain ⟨Z,hz,zlim⟩ := settled (Matrix.of Y) hy l il (fun _ _ => Iff.rfl)
  choose W hw wlim using fun n => settled (X n) (hX n) (e n) (idems n) (fun _ _ => Iff.rfl)
  have sub : ∀ᶠ n in atTop, ∀ i j, l i j → e n i j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : l i j
    · filter_upwards [(cv i j).eventually (lt_mem_nhds h)] with n hn
      exact fun _ => hn
    · exact Eventually.of_forall (fun _ h' => (h h').elim)
  have many : ∃ᶠ n in atTop, ∃ i, 1/(Fintype.card Q : ℝ) ≤ Z i i - W n i i := by
    apply Eventually.frequently
    filter_upwards [sub] with n hn
    exact lostDiagonal hz (hw n) il (idems n) hn hr hq (by unfold l; rw [rq]; simp) (edge n)
  obtain ⟨i,hi⟩ := frequently_exists.mp many
  obtain ⟨n,hn⟩ := hi.exists
  refine ⟨i,Z i i,by linarith only [hn,(hw n).1.1 i i],capP hz.1 i i,?_⟩
  intro M δ hp
  have facInf : Tendsto fac atTop atTop := tendsto_atTop_mono (fun k => (facBounds k).2) tendsto_id
  have zt : Tendsto (fun n : ℕ => ∑ i, ((Matrix.of Y)^n) i i) atTop (𝓝 (∑ i, Z i i)) :=
    tendsto_finsetSum _ (fun i _ => zlim i i)
  have dz := ((zlim i i).comp facInf).eventually (lt_mem_nhds (sub_lt_self (Z i i) hp))
  have tz := (zt.comp facInf).eventually (lt_mem_nhds (sub_lt_self (∑ j, Z j j) hp))
  obtain ⟨k,hk,near,dnear⟩ := ((eventually_ge_atTop M.states.length).and (tz.and dz)).exists
  have ct : Tendsto (fun n => ∑ i, (X n ^ fac k) i i) atTop
      (𝓝 (∑ i, ((Matrix.of Y)^fac k) i i)) :=
    tendsto_finsetSum _ (fun i _ => (LT.Closure.contPower (fac k) i i).continuousAt.tendsto.comp conv)
  have early : ∀ᶠ n in atTop, (∑ i, Z i i) - δ < ∑ i, (X n ^ fac k) i i :=
    ct.eventually (lt_mem_nhds near)
  have de : ∀ᶠ n in atTop, Z i i - δ < (X n ^ fac k) i i :=
    (LT.Closure.contPower (fac k) i i).continuousAt.tendsto.comp conv |>.eventually
      (lt_mem_nhds dnear)
  obtain ⟨b,drop,hb,top,dtop⟩ := (hi.and_eventually (sub.and (early.and de))).exists
  have jump := traceJump hz (hw b) il (idems b) hb hr hq (by unfold l; rw [rq]; simp) (edge b)
  change (∑ i, W b i i) + 1 ≤ ∑ i, Z i i at jump
  have wt : Tendsto (fun n : ℕ => ∑ i, (X b ^ n) i i) atTop (𝓝 (∑ i, W b i i)) :=
    tendsto_finsetSum _ (fun i _ => wlim b i i)
  have dw := ((wlim b i i).comp facInf).eventually (gt_mem_nhds (lt_add_of_pos_right (W b i i) hp))
  have tw := (wt.comp facInf).eventually (gt_mem_nhds (lt_add_of_pos_right (∑ j, W b j j) hp))
  obtain ⟨m,hm,bot,dbot⟩ := ((eventually_ge_atTop M.states.length).and (tw.and dw)).exists
  refine ⟨blocks (w b) (fac k),blocks (w b) (fac m),facSame M (w b) k m hk hm,?_,?_,?_⟩
  · simp only [LT.Quant.toPower]
    change (∑ i, (X b ^ fac m) i i) < (∑ i, W b i i) + δ at bot
    change 1 - 2 * δ < (∑ i, (X b ^ fac k) i i) - ∑ i, (X b ^ fac m) i i
    linarith only [top,bot,jump]
  · rw [LT.Quant.toPower]
    exact dtop
  · rw [LT.Quant.toPower]
    exact lt_of_lt_of_le dbot (add_le_add_left (by linarith only [drop]) _)

/-- The same diagonal and limiting high value work against all finite machines. -/
theorem diagonalWindow (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (bad : ¬ RealLeaktight (table P)) :
    ∃ (i : Q) (a : ℝ), 1 / (Fintype.card Q : ℝ) ≤ a ∧ a ≤ 1 ∧
      ∀ (M : Machine A) (δ : ℝ), 0 < δ →
        ∃ u v, M.run u = M.run v ∧ a - δ < table P u i i ∧
          table P v i i < a - 1 / (Fintype.card Q : ℝ) + δ := by
  obtain ⟨i,a,lo,hi,win⟩ := traceWindow P sto bad
  refine ⟨i,a,lo,hi,?_⟩
  intro M δ hp
  obtain ⟨u,v,same,_,gap⟩ := win M δ hp
  exact ⟨u,v,same,gap⟩

theorem diagonalFloor (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (bad : ¬ RealLeaktight (table P)) :
    ∃ i : Q, ∀ (M : Machine A) (out : M.Q → ℝ) (ε : ℝ),
      ε < 1 / (2 * (Fintype.card Q : ℝ)) →
        ∃ w, ε < |table P w i i - out (M.run w)| := by
  obtain ⟨i,a,_,_,window⟩ := diagonalWindow P sto bad
  refine ⟨i,?_⟩
  intro M out ε tiny
  have two : 2*ε < 1/(Fintype.card Q : ℝ) := by
    rw [show 1/(2*(Fintype.card Q : ℝ)) = (1/(Fintype.card Q : ℝ))/2 by ring] at tiny
    linarith only [tiny]
  let δ := (1/(Fintype.card Q : ℝ) - 2*ε)/4
  obtain ⟨u,v,same,hi,lo⟩ := window M δ (by unfold δ; linarith only [two])
  by_contra! bound
  have x := (abs_le.mp (bound u)).2
  have y := (abs_le.mp (bound v)).1
  rw [same] at x
  unfold δ at hi lo
  linarith only [two,x,y,hi,lo]

theorem eighthFloor (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (bad : ¬ RealLeaktight (table P)) :
    ∃ i : Q, ∀ (M : Machine A) (out : M.Q → Q → Q → ℝ),
      ∃ w, 1/(8*(Fintype.card Q : ℝ)) < |table P w i i - out (M.run w) i i| := by
  obtain ⟨i,fail⟩ := diagonalFloor P sto bad
  refine ⟨i,fun M out => fail M (fun q => out q i i) _ ?_⟩
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [hd])

theorem diagonalGrid (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (bad : ¬ RealLeaktight (table P)) :
    ∃ (i : Q) (k : ℕ), 0 < k ∧ k < 4 * Fintype.card Q ∧
      ¬ RealSeparates (fun w => table P w i i)
         (k * (1 / (4 * (Fintype.card Q : ℝ)))) (1 / (4 * (Fintype.card Q : ℝ))) := by
  obtain ⟨i,a,ale,ahi,window⟩ := diagonalWindow P sto bad
  let d : ℝ := Fintype.card Q
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let h := 1/(4*d)
  have hp : 0 < h := by unfold h; positivity
  have four : 4*h = 1/d := by unfold h; field_simp
  let b := a - 1/d
  have bn : 0 ≤ b := sub_nonneg.mpr ale
  let k := ⌊b/h⌋₊ + 1
  have kval : (k:ℝ) = ⌊b/h⌋₊ + (1:ℝ) := by unfold k; push_cast; rfl
  have high : b < k*h := (div_lt_iff₀ hp).mp (by rw [kval]; exact Nat.lt_floor_add_one _)
  have low : (k:ℝ)*h ≤ b + h := by
    rw [kval,add_mul,one_mul]
    exact add_le_add_left ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg bn hp.le))) _
  have top : k*h+h < a := by unfold b at low; linarith only [low,four,hp]
  have kb : (k:ℝ) < 4*d := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [show 4*d*h=1 by unfold h; field_simp]
    linarith only [top,hp,ahi]
  refine ⟨i,k,Nat.succ_pos _,by unfold d at kb; exact_mod_cast kb,?_⟩
  rintro ⟨L,⟨M,recog⟩,accept,reject⟩
  let δ := min (k*h-b) (a-(k*h+h))
  have dp : 0 < δ := lt_min (sub_pos.mpr high) (sub_pos.mpr top)
  obtain ⟨u,v,eq,hu,hv⟩ := window M δ dp
  have lu : L u := accept u (by
    change (k:ℝ)*h+h ≤ table P u i i
    linarith only [hu,show δ ≤ a-(k*h+h) from min_le_right _ _])
  have lv : (k:ℝ)*h < table P v i i := reject v ((recog u v eq).mp lu)
  change table P v i i < b + δ at hv
  linarith only [lv,hv,show δ ≤ k*h-b from min_le_left _ _]

end
end LT.Paths
namespace LT.Paths
open LT.Input LT.Lower LT.Sem
noncomputable section

variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- One machine, one prescribed accuracy, only diagonal entries. -/
def DiagonalAt (p : Table A Q) (ε : ℝ) : Prop :=
  ∃ M : Machine A, ∃ out : M.Q → Q → ℝ, ∀ w i, |p w i i - out (M.run w) i| ≤ ε

/-- One singleton acceptance test per state at each internal mesh point. -/
def DiagonalGrid (p : Table A Q) : Prop :=
  ∀ (i : Q) (k : ℕ), 0 < k → k < 4 * Fintype.card Q →
    RealSeparates (fun w => p w i i)
      (k * (1 / (4 * (Fintype.card Q : ℝ)))) (1 / (4 * (Fintype.card Q : ℝ)))

omit [DecidableEq Q] in
theorem gridOfApprox {p : Table A Q} (approx : RealMatrixApprox p) : DiagonalGrid p := by
  let h := 1/(4*(Fintype.card Q : ℝ))
  have hd : (0:ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < h := by unfold h; positivity
  obtain ⟨M,out,bound⟩ := approx (h/2) (half_pos hp)
  intro i k _ _
  let x := k*h
  refine ⟨fun w => x+h/2 < out (M.run w) i i,⟨M,?_⟩,?_,?_⟩
  · intro u v eq
    simp only [eq]
  · intro w hw
    change x+h ≤ p w i i at hw
    linarith only [hw,(abs_lt.mp (bound w i i)).2]
  · intro w hw
    change x < p w i i
    linarith only [hw,(abs_lt.mp (bound w i i)).1]

variable [Fintype A]

theorem diagonalIff (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    {ε : ℝ} (pos : 0 < ε) (tiny : ε < 1 / (2 * (Fintype.card Q : ℝ))) :
    DiagonalAt (table P) ε ↔ RealLeaktight (table P) := by
  constructor
  · rintro ⟨M,out,near⟩
    by_contra bad
    obtain ⟨i,fail⟩ := diagonalFloor P sto bad
    obtain ⟨w,hw⟩ := fail M (fun q => out q i) ε tiny
    exact hw.not_ge (near w i)
  · intro safe
    obtain ⟨_,⟨s⟩⟩ := supplies P sto
    obtain ⟨M,out,near⟩ := (realMatrixIff s).mpr safe ε pos
    exact ⟨M,fun q i => out q i i,fun w i => (near w i i).le⟩

theorem gridIff (P : A → Matrix Q Q ℝ) (sto : Stochastic P) :
    DiagonalGrid (table P) ↔ RealLeaktight (table P) := by
  constructor
  · intro grid
    by_contra bad
    obtain ⟨i,k,kp,kb,fail⟩ := diagonalGrid P sto bad
    exact fail (grid i k kp kb)
  · intro safe
    obtain ⟨_,⟨s⟩⟩ := supplies P sto
    exact gridOfApprox ((realMatrixIff s).mpr safe)

end
end LT.Paths

namespace LT.Poly
open LT.Lower
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
  {U V : Lang A}
def marked (U : Lang A) (a : A) (V : Lang A) : Lang A :=
  fun w => ∃ x y, U x ∧ V y ∧ w = x ++ a::y

/-- Polynomial closure of the Boolean algebra of support fibres.
No complementation of marked products is allowed. -/
inductive Pol (p : Table A Q) : Lang A → Prop where
  | base (f : Graph.Rel Q → Prop) : Pol p (fun w => f (supp p w))
  | union {U V : Lang A} : Pol p U → Pol p V → Pol p (fun w => U w ∨ V w)
  | mark {U V : Lang A} : Pol p U → (a : A) → Pol p V → Pol p (marked U a V)

theorem suppCat (s : System p qs d) (x y : List A) :
    supp p (x++y) = comp (supp p x) (supp p y) :=
  funext fun i => funext fun j => propext
    (exactProd s.toLaw (x:=x) (y:=y) (l:=supp p x) (r:=supp p y)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) i j).symm

theorem regular (s : System p qs d) (h : Pol p U) : Recognized U := by
  induction h with
  | base f =>
    exact recognizeSupport qs s.full (supp p)
      (fun w a i j => by rw [suppCat s]; rfl) f
  | union _ _ x y => exact recognize_union x y
  | @mark L R _ a _ x y =>
    have e : marked L a R = cat L (cat (fun w => w = [a]) R) := by
      funext w; apply propext
      constructor
      · rintro ⟨u,v,l,r,rfl⟩
        exact ⟨u,a::v,l,⟨[a],v,rfl,r,rfl⟩,rfl⟩
      · rintro ⟨u,v,l,⟨a',b,rfl,r,rfl⟩,rfl⟩
        exact ⟨u,b,l,r,rfl⟩
    rw [e]; exact recognize_cat x (recognize_cat (recognize_atom _) y)

theorem indexed {I : Type} (is : List I) (f : I → Lang A) (all : ∀ i ∈ is, Pol p (f i)) :
    Pol p (fun w => ∃ i ∈ is, f i w) := by
  induction is with
  | nil =>
    rw [show (fun w => ∃ i ∈ ([] : List I), f i w) = (fun _ => False) by funext; simp]
    exact Pol.base (fun _ => False)
  | cons i is ih =>
    simp only [List.exists_mem_cons_iff]
    exact Pol.union (all i (by simp)) (ih (fun j m => all j (by simp [m])))

theorem concat (s : System p qs d) (u : Pol p U) (v : Pol p V) :
    Pol p (cat U V) := by
  classical
  induction u with
  | base f =>
    let L : Lang A := fun w => f (supp p w)
    let F (a : A) : Lang A := marked (fun w => f (comp (supp p w) (supp p [a]))) a V
    have e : cat L V = fun w => (L [] ∧ V w) ∨ ∃ a ∈ s.alphabet, F a w := by
      funext w; apply propext; constructor
      · rintro ⟨x,y,hx,hy,rfl⟩
        cases x using List.reverseRecOn with
        | nil => exact .inl ⟨hx,hy⟩
        | append_singleton x a =>
          unfold L at hx; rw [suppCat s] at hx
          exact .inr ⟨a,s.finiteAlphabet _,x,y,hx,hy,by simp⟩
      · rintro (⟨l,r⟩ | ⟨a,_,x,y,l,r,rfl⟩)
        · exact ⟨[],w,l,r,rfl⟩
        · exact ⟨x++[a],y,by unfold L; rwa [suppCat s],r,by simp⟩
    change Pol p (cat L V)
    rw [e]
    apply Pol.union
    · by_cases h : L []
      · simpa [h] using v
      · simp only [h,false_and]; exact Pol.base (fun _ => False)
    · exact indexed s.alphabet F (fun a _ => Pol.mark (Pol.base (fun r => f (comp r (supp p [a])))) a v)
  | @union X Y _ _ x y =>
    have e : cat (fun w => X w ∨ Y w) V = fun w => cat X V w ∨ cat Y V w := by
      funext w; apply propext
      constructor
      · rintro ⟨m,n,h,k,rfl⟩
        exact h.elim (fun l => .inl ⟨m,n,l,k,rfl⟩) (fun l => .inr ⟨m,n,l,k,rfl⟩)
      · rintro (⟨m,n,h,k,rfl⟩ | ⟨m,n,h,k,rfl⟩)
        · exact ⟨m,n,.inl h,k,rfl⟩
        · exact ⟨m,n,.inr h,k,rfl⟩
    rw [e]; exact .union x y
  | @mark X Y x a _ _ y =>
    have e : cat (marked X a Y) V = marked X a (cat Y V) := by
      funext w; apply propext
      constructor
      · rintro ⟨_,v',⟨m,n,h,k,rfl⟩,r,rfl⟩
        exact ⟨m,n++v',h,⟨n,v',k,r,rfl⟩,by simp⟩
      · rintro ⟨m,_,h,⟨n,v',k,r,rfl⟩,rfl⟩
        exact ⟨m++a::n,v',⟨m,n,h,k,rfl⟩,r,by simp⟩
    rw [e]; exact .mark x _ y

/-- Saturating the empty spaces between markers introduces only words
that reproduce a matrix already attained by the original language. -/
def Enlarge (p : Table A Q) (U : Lang A) :=
  ∃ L : Lang A, Pol p L ∧ (∀ w, U w → L w) ∧ ∀ w, L w → ∃ v, U v ∧ p w = p v

theorem appendEq (s : System p qs d) {x y a b : List A} (l : p x = p a) (r : p y = p b) :
    p (x++y) = p (a++b) := by
  funext i j
  rw [s.prod,s.prod,l,r]

theorem wide {D : Type} {B : Blocks A D} (s : System p qs d)
    (id : ∀ x, supp p x = supp p [] → p x = p [])
    (gap : ∀ z, Pol p (B.gap z)) : Rules B (Enlarge p) := by
  let J : Lang A := fun w => supp p w = supp p []
  have j : Pol p J := Pol.base (fun e => e = supp p [])
  constructor
  · exact ⟨J,j,by rintro x rfl; rfl,fun x h => ⟨[],rfl,id x h⟩⟩
  · intro a
    refine ⟨marked J a J,.mark j a j,?_,?_⟩
    · rintro w rfl; exact ⟨[],[],rfl,rfl,rfl⟩
    · rintro w ⟨x,y,l,r,rfl⟩
      exact ⟨[a],rfl,appendEq s (id x l) (appendEq s (x:=[a]) rfl (id y r))⟩
  · exact fun z => ⟨_,gap z,fun _ h => h,fun w h => ⟨w,h,rfl⟩⟩
  · rintro M N ⟨L,x,sub,l⟩ ⟨R,y,inc,r⟩
    refine ⟨_,concat s x y,?_,?_⟩
    · rintro w ⟨a,b,f,g,rfl⟩; exact ⟨a,b,sub a f,inc b g,rfl⟩
    · rintro w ⟨a,b,f,g,rfl⟩
      obtain ⟨i,m,e⟩ := l a f
      obtain ⟨k,n,d'⟩ := r b g
      exact ⟨i++k,⟨i,k,m,n,rfl⟩,appendEq s e d'⟩


theorem polySeparation (s : System p qs d) (forest : Forest p)
    (identity : ∀ x, supp p x = supp p [] → p x = p [])
    (f : Test Q) (i : Q) (x y : ℝ) (hy : 0 < y) :
    ∃ L, Pol p L ∧ Recognized L ∧
      (∀ w, x+y ≤ mean (p w i) f.val qs → L w) ∧
      (∀ w, L w → x < mean (p w i) f.val qs) := by
  classical
  obtain ⟨H,hH⟩ := forest
  let law := s.toLaw
  let δ := Lower.floorAt d H
  obtain ⟨pos,small⟩ := Lower.bounds law.pos law.small H
  have cap : δ ≤ 1 := le_trans small law.small
  obtain ⟨B,good,gap⟩ := makeBlocks law s.alphabet s.finiteAlphabet H
  let same := fun (z : Tag Q) (i j : Q) =>
    Graph.Recurrent z.val.2 i ∧ z.val.2 i j
  obtain ⟨E,T,valEq,relEq,evalRow,dual⟩ := makeModel law s.start s.unit same
  have forest' : ∃ h, ∀ w, Tree B h w := by
    refine ⟨H,?_⟩
    intro w
    obtain ⟨l,e,tree⟩ := hH w
    exact eraseTree law H B good tree (Nat.le_refl H)
  have hdec : Decays (1-δ) := by
    have hpos : 0 < δ := pos
    exact geometric (by grind) (by grind)
  let C : Certificate B E T δ := {
    qs := qs
    full := law.full
    low := fun z => z.val.1
    high := fun z => z.val.2
    graph := fun z => z.property.1
    shape := by
      intro z i j
      rw [relEq]
    pos := pos
    cap := cap
    p := p
    nn := law.nn
    unitMass := law.unitMass
    evalRow := evalRow
    dual := dual
    lower := fun z x ok => ((good z x).mp ok).2
    middle := gap
    next := by
      intro w a i j
      have ez (v : List A) : Lower.Exact p v (Lower.supp p v) := fun _ _ => Iff.rfl
      exact (Lower.exactProd law (ez w) (ez [a]) i j).symm
  }

  have polgap (z : Tag Q) : Pol p (B.gap z) := by
    let F := fun r : Graph.Rel Q => (∀ i j, r i j ↔ z.val.2 i j) ∨ (∀ i j, r i j ↔ i = j)
    rw [show B.gap z = fun w => F (supp p w) from funext fun w => propext (gap z w)]
    exact .base F
  obtain ⟨k,hk⟩ := forest'
  obtain ⟨us,mem,hit⟩ := treeCover (wide s identity polgap)
    (window_of_local C.localOfRows hdec) k (y/2) (by linarith)
  let score := fun w => mean (p w i) f.val qs
  let good := fun U : Lang A => ∃ w, U w ∧ x+y ≤ score w ∧ ∀ v, U v → E.dist w v ≤ y/2
  let S := us.filter (fun U => decide (good U))
  have ext : ∀ U ∈ us, ∃ L : Lang A, Pol p L ∧ (∀ w, U w → L w) ∧
      ∀ w, L w → ∃ v, U v ∧ p w = p v := mem
  choose! L lp sub back using ext
  have small : Pol p (fun w => ∃ U ∈ S, L U w) :=
    indexed S L (fun U h => lp U (List.mem_filter.mp h).1)
  refine ⟨_,small,regular s small,?_,?_⟩
  · intro w hw
    obtain ⟨U,u,uw,h⟩ := hit w (hk w)
    exact ⟨U,List.mem_filter.mpr ⟨u,decide_eq_true ⟨w,uw,hw,h⟩⟩,sub U u w uw⟩
  · rintro w ⟨U,u,uw⟩
    obtain ⟨m,h⟩ := List.mem_filter.mp u
    obtain ⟨a,_,hi,dist⟩ := of_decide_eq_true h
    obtain ⟨b,ub,e⟩ := back U m w uw
    have read := C.readBound f i a b
    rw [evalRow,evalRow,valEq] at read
    rw [e]
    unfold score at hi
    linarith [dist b ub]

open LT.Input
variable [Fintype A] [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem separator (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (safe : Sem.RealLeaktight (table P)) (accept : Q → Prop)
    (i : Q) (x y : ℝ) (hy : 0 < y) :
    ∃ L, Pol (table P) L ∧ Recognized L ∧
      (∀ w, x+y ≤ mean (table P w i) (indicator accept).val (states Q) → L w) ∧
      (∀ w, L w → x < mean (table P w i) (indicator accept).val (states Q)) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  have alg := (Sem.characterization s).mp (Sem.semantic_iff_real.mpr safe)
  refine polySeparation s (certify s (factorizeSystem s) alg) ?_ (indicator accept) i x y hy
  intro w same
  have zero (i j : Q) (ne : j ≠ i) : table P w i j = 0 := by
    have n : ¬supp (table P) w i j := by
      rw [same]
      simp [supp,table,Ne.symm ne]
    exact le_antisymm (le_of_not_gt n) ((row P sto w i).1 j)
  funext a b
  by_cases eq : b = a
  · subst b
    have h := (row P sto w a).2
    rw [Finset.sum_eq_single a (fun j _ ne => zero _ j ne) (by simp)] at h
    rw [h]; simp [table]
  · rw [zero a b eq]; simp [table,Ne.symm eq]

end LT.Poly

/-! # A second route using only ordinary idempotent supports

The compactness argument is applied at the level of one factor. It supplies
a uniform positive floor on the support of a *limit* in the same support
fibre. The low relation is allowed to depend on the factor and need not
belong to any Markov monoid. All later products are combinatorial.
-/
namespace LT.Simon
open Graph Lower Sem
noncomputable section

variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ}
  {l e u v : Rel Q} {x y : List A}

private theorem minima {X : Type} (P : X → ℝ → Prop)
    (one : ∀ x, ∃ b, 0 < b ∧ P x b) (down : ∀ x b t, t ≤ b → P x b → P x t)
    (xs : List X) : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ x ∈ xs, P x b := by
  induction xs with
  | nil => exact ⟨1,one_pos,le_rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,bp,b1,h⟩ := ih
    obtain ⟨t,tp,p⟩ := one x
    refine ⟨min b t,lt_min bp tp,(min_le_left _ _).trans b1,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact down _ _ _ (min_le_right _ _) p
    · exact down _ _ _ (min_le_left _ _) (h _ m)

/-- Realizes is the support-level image of a compact fibre. -/
theorem limitWitness (s : System p qs d) (r : Realizes p l e) :
    ∃ w : ℕ → List A, Converges p w ∧ limitSupport p w = l ∧
      ∀ n, supp p (w n) = e := by
  obtain ⟨b,hb,_,pick⟩ := r
  choose w ws using fun n => pick _ (Sem.halfPos n)
  obtain ⟨xs,full⟩ := Sem.pairs qs s.full
  obtain ⟨g,large,cg⟩ := Sem.compact xs full (fun n z => p (w n) z.1 z.2)
    (fun n z => ⟨s.nn _ _ _,Sem.cap s _ _ _⟩)
  refine ⟨fun n => w (g n),fun i j => cg (i,j),?_,?_⟩
  · funext i j
    apply propext
    constructor
    · intro pos
      by_contra bad
      apply disjoint pos
      intro t ht
      obtain ⟨N,hN⟩ := Sem.halfLimit t ht
      exact ⟨N,fun n hn => ((ws (g n)).2.2 i j bad).trans_lt
        (hN (g n) (hn.trans (large n)))⟩
    · exact fun edge => ⟨b,hb,0,fun n _ => (ws (g n)).2.1 i j edge⟩
  · exact fun n => funext fun i => funext fun j => propext ((ws (g n)).1 i j).symm

theorem floorOfLimit (s : System p qs d) {w : ℕ → List A} (c : Converges p w)
    (ex : ∀ n, Exact p (w n) e) :
    Realizes p (limitSupport p w) e ∧ ∃ b : ℝ, 0 < b ∧
      ∃ N : ℕ, ∀ n ≥ N, Thick p (limitSupport p w) (w n) b := by
  classical
  let l := limitSupport p w
  obtain ⟨xs,full⟩ := Sem.pairs qs s.full
  let P := fun z : Q × Q => fun b : ℝ => l z.1 z.2 →
    ∃ N : ℕ, ∀ n ≥ N, b ≤ p (w n) z.1 z.2
  have one (z : Q × Q) : ∃ b, 0 < b ∧ P z b := by
    by_cases h : l z.1 z.2
    · obtain ⟨b,bp,hh⟩ := h
      exact ⟨b,bp,fun _ => hh⟩
    · exact ⟨1,one_pos,fun a => False.elim (h a)⟩
  have down (z : Q × Q) (b t : ℝ) (tb : t ≤ b) (h : P z b) : P z t := by
    intro a
    obtain ⟨N,k⟩ := h a
    exact ⟨N,fun n hn => tb.trans (k n hn)⟩
  obtain ⟨b,bp,b1,hb⟩ := minima P one down xs
  let T := fun z : Q × Q => fun n => l z.1 z.2 → b ≤ p (w n) z.1 z.2
  have each (z : Q × Q) : ∃ N : ℕ, ∀ n ≥ N, T z n := by
    by_cases h : l z.1 z.2
    · obtain ⟨N,g⟩ := hb z (full z) h
      exact ⟨N,fun n hn _ => g n hn⟩
    · exact ⟨0,fun _ _ a => False.elim (h a)⟩
  obtain ⟨N,all⟩ := Sem.together xs T each
  have thick (n : ℕ) (hn : N ≤ n) : Thick p l (w n) b :=
    fun i j => all (i,j) (full _) n hn
  refine ⟨⟨b,bp,b1,?_⟩,b,bp,N,thick⟩
  intro t ht
  obtain ⟨K,hK⟩ := sandwich s c t ht
  refine ⟨w (N+K),ex _,thick _ (by omega),?_⟩
  intro i j miss
  exact le_of_not_gt (fun high => miss ((hK _ (by omega) i j).1 high.le))

theorem oneFibre (s : System p qs d) (e : Rel Q) :
    ∃ b : ℝ, 0 < b ∧ ∀ w, Exact p w e → ∃ l, Realizes p l e ∧ Thick p l w b := by
  classical
  by_contra h
  have fail (n : ℕ) : ∃ w, Exact p w e ∧
      ¬ ∃ l, Realizes p l e ∧ Thick p l w (rate (1/2) n) := by
    by_contra no
    exact h ⟨_,Sem.halfPos n,fun w ex => Classical.byContradiction (fun hn => no ⟨w,ex,hn⟩)⟩
  choose u hu using fail
  obtain ⟨xs,full⟩ := Sem.pairs qs s.full
  obtain ⟨g,large,cg⟩ := Sem.compact xs full (fun n z => p (u n) z.1 z.2)
    (fun n z => ⟨s.nn _ _ _,Sem.cap s _ _ _⟩)
  have c : Converges p (fun n => u (g n)) := fun i j => cg (i,j)
  obtain ⟨r,b,bp,N,lo⟩ := floorOfLimit s c (fun n => (hu (g n)).1)
  obtain ⟨K,small⟩ := Sem.halfLimit b bp
  have bd := small (g (N+K)) (by have := large (N+K); omega)
  exact (hu (g (N+K))).2 ⟨_,r,fun i j a => bd.le.trans (lo _ (by omega) i j a)⟩

theorem uniformFloor (s : System p qs d) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ (e : Rel Q) w, Exact p w e →
    ∃ l, Realizes p l e ∧ Thick p l w b := by
  obtain ⟨ys,full⟩ := Adapter.relationsListed qs s.full
  let P := fun e : Rel Q => fun b : ℝ => ∀ w, Exact p w e →
    ∃ l, Realizes p l e ∧ Thick p l w b
  have down (e : Rel Q) (b t : ℝ) (tb : t ≤ b) (h : P e b) : P e t := by
    intro w ex
    obtain ⟨l,r,th⟩ := h w ex
    exact ⟨l,r,fun i j a => tb.trans (th i j a)⟩
  obtain ⟨b,bp,b1,h⟩ := minima P (oneFibre s) down (ys.map Prod.fst)
  exact ⟨b,bp,b1,fun e => h e (List.mem_map.mpr ⟨(e,e),full _,rfl⟩)⟩

theorem realizedSubset (r : Realizes p l e) : ∀ i j, l i j → e i j := by
  obtain ⟨b,bp,_,h⟩ := r
  obtain ⟨w,x,t,_⟩ := h 1 one_pos
  exact fun i j a => (x i j).mpr (bp.trans_le (t i j a))

theorem realizedSerial (s : System p qs d) (r : Realizes p l e) : Serial l := by
  obtain ⟨_,_,_,h⟩ := r
  obtain ⟨t,tp,sum⟩ := Sem.smallSum qs (1/2) (by norm_num)
  obtain ⟨w,_,_,thin⟩ := h t tp
  intro i
  by_contra fail
  have m := sum (p w i) (fun j => thin i j (fun a => fail ⟨j,a⟩))
  rw [s.unitMass] at m
  norm_num at m

theorem realizedGood (s : System p qs d) (safe : RealLeaktight p)
    (r : Realizes p l e) (il : Idempotent l) (ie : Idempotent e) : Good l e := by
  refine ofIdempotent (realizedSerial s r) il ie (fun {_ _} h => realizedSubset r _ _ h) ?_
  obtain ⟨w,c,eq,ex⟩ := limitWitness s r
  intro i j hi hj edge
  by_contra miss
  apply semantic_iff_real.mpr safe w
  refine ⟨fun n => by rw [ex]; exact ie,c,by rw [eq]; exact il,
    i,j,by rw [eq]; exact hi,by rw [eq]; exact hj,?_,?_⟩
  · apply zeroOfNotPos (c i j)
    change ¬ limitSupport p w i j
    rwa [eq]
  · intro n
    change supp p (w n) i j
    rwa [ex]

def Keeps (e l : Rel Q) := Serial l ∧ ∀ i j, l i j → i = j ∨ e i j

def Effect (e l : Rel Q) :=
  (∀ i, ∃ k, l i k ∧ Recurrent e k) ∧
  ∀ i, Recurrent e i → ∃ k, ∀ j, e i j → l j k

private theorem recurrentMove (ie : Idempotent e) {i j : Q}
    (hi : Recurrent e i) (ij : e i j) : Recurrent e j :=
  fun k jk => ie.transitive (hi k (ie.transitive ij jk)) ij

private theorem before (ie : Idempotent e) (ku : Keeps e u) (en : Effect e v) :
    Effect e (comp u v) := by
  constructor
  · intro i
    obtain ⟨j,ij⟩ := ku.1 i
    obtain ⟨k,jk,hk⟩ := en.1 j
    exact ⟨k,⟨j,ij,jk⟩,hk⟩
  · intro i hi
    obtain ⟨k,all⟩ := en.2 i hi
    refine ⟨k,?_⟩
    intro j ij
    obtain ⟨m,jm⟩ := ku.1 j
    refine ⟨m,jm,all m ?_⟩
    rcases ku.2 j m jm with eq|h
    · rwa [← eq]
    exact ie.transitive ij h

private theorem after (ie : Idempotent e) (en : Effect e u) (kv : Keeps e v) :
    Effect e (comp u v) := by
  constructor
  · intro i
    obtain ⟨j,ij,hj⟩ := en.1 i
    obtain ⟨k,jk⟩ := kv.1 j
    refine ⟨k,⟨j,ij,jk⟩,?_⟩
    rcases kv.2 j k jk with eq|h
    · rwa [← eq]
    exact recurrentMove ie hj h
  · intro i hi
    obtain ⟨j,all⟩ := en.2 i hi
    obtain ⟨k,jk⟩ := kv.1 j
    exact ⟨k,fun m im => ⟨j,all m im,jk⟩⟩

private theorem square (ie : Idempotent e) : comp e e = e :=
  funext fun i => funext fun j => propext (ie i j).symm

def fold : List (Rel Q) → Rel Q
  | [] => Eq
  | m :: ms => comp m (fold ms)

private theorem foldCat (x y : List (Rel Q)) :
    fold (x ++ y) = comp (fold x) (fold y) := by
  induction x with
  | nil => exact (Adapter.leftRel _).symm
  | cons a xs ih => rw [List.cons_append,fold,fold,ih,Adapter.assocRel]

private theorem realizedFold (s : System p qs d) (ie : Idempotent e)
    {xs : List (Rel Q)} (all : ∀ m ∈ xs, Realizes p m e) (ne : xs ≠ []) :
    Realizes p (fold xs) e := by
  induction xs with
  | nil => contradiction
  | cons m ms ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp all
    by_cases z : ms = []
    · rw [z,fold,fold,Adapter.rightRel]; exact a
    have q := mulReal s a (ih b z)
    rw [square ie] at q
    exact q

private theorem keepsFold (s : System p qs d) (ie : Idempotent e)
    {xs : List (Rel Q)} (all : ∀ m ∈ xs, Realizes p m e) : Keeps e (fold xs) := by
  by_cases z : xs = []
  · rw [z,fold]; exact ⟨fun i => ⟨i,rfl⟩,fun _ _ h => Or.inl h⟩
  have r := realizedFold s ie all z
  exact ⟨realizedSerial s r,fun _ _ h => Or.inr (realizedSubset r _ _ h)⟩

theorem collisionEffect (s : System p qs d) (safe : RealLeaktight p) (ie : Idempotent e)
    (ku : Keeps e u) (rv : Realizes p v e) (eq : comp u v = u) : Effect e u := by
  obtain ⟨n,idem⟩ := PowerBridge.idempotentPower qs s.full v
  have powers (m : ℕ) : Realizes p (PowerBridge.power v (m+1)) e ∧
      comp u (PowerBridge.power v (m+1)) = u := by
    induction m with
    | zero => rw [PowerBridge.power,PowerBridge.power,Adapter.leftRel]; exact ⟨rv,eq⟩
    | succ m ih =>
      have r := mulReal s ih.1 rv
      rw [square ie] at r
      refine ⟨r,?_⟩
      rw [PowerBridge.power,← Adapter.assocRel,ih.2,eq]
  have g := realizedGood s safe (powers n).1 idem ie
  have z : Effect e (PowerBridge.power v (n+1)) := by
    refine ⟨enterHigh g qs s.full,?_⟩
    intro i hi
    obtain ⟨k,_,_,h⟩ := rowColumn g qs s.full hi
    exact ⟨k,h⟩
  exact (powers n).2 ▸ before ie ku z

variable [Fintype Q]

def size (Q : Type) [Fintype Q] := 2 ^ (Fintype.card Q ^ 2)

theorem size_pos (Q : Type) [Fintype Q] : 0 < size Q := by unfold size; positivity

private theorem cutLoop (xs : List (Rel Q)) (len : size Q ≤ xs.length) :
    ∃ a b c : List (Rel Q), b ≠ [] ∧ xs = (a++b)++c ∧ fold (a++b) = fold a := by
  classical
  let f : Fin (size Q + 1) → Rel Q := fun i => fold (xs.take i.val)
  have n : Fintype.card (Rel Q) = size Q := by
    unfold Graph.Rel size
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_prop,← pow_mul,pow_two (Fintype.card Q)]
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [n,Fintype.card_fin]; omega)
  have cut (q t : Fin (size Q+1)) (lt : q < t) (e : f q = f t) :
      ∃ a b c : List (Rel Q), b ≠ [] ∧ xs = (a++b)++c ∧ fold (a++b) = fold a := by
    have qt : q.val < t.val := lt
    have tl : t.val ≤ xs.length := by omega
    let b := (xs.take t.val).drop q.val
    have app : xs.take q.val ++ b = xs.take t.val := by
      have h := List.take_append_drop q.val (xs.take t.val)
      rwa [List.take_take,min_eq_left qt.le] at h
    refine ⟨xs.take q.val,b,xs.drop t.val,?_,?_,?_⟩
    · have l : b.length = t.val-q.val := by
        unfold b; rw [List.length_drop,List.length_take_of_le tl]
      intro h
      rw [h,List.length_nil] at l
      omega
    · rw [app,List.take_append_drop]
    · rw [app]; exact e.symm
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact cut i j lt eq
  · exact cut j i lt eq.symm

theorem jointEffect (s : System p qs d) (safe : RealLeaktight p) (ie : Idempotent e)
    {xs : List (Rel Q)} (all : ∀ m ∈ xs, Realizes p m e) (len : size Q ≤ xs.length) :
    Effect e (fold xs) := by
  obtain ⟨a,b,c,ne,rfl,loop⟩ := cutLoop xs len
  rw [List.forall_mem_append,List.forall_mem_append] at all
  rw [foldCat] at loop
  have z := collisionEffect s safe ie (keepsFold s ie all.1.1) (realizedFold s ie all.1.2 ne) loop
  rw [foldCat,foldCat,loop]
  exact after ie z (keepsFold s ie all.2)

omit [Fintype Q] in
private theorem chooseLow (s : System p qs d) (e : Rel Q) {b : ℝ} (bp : 0 < b)
    (floor : ∀ w, Exact p w e → ∃ l, Realizes p l e ∧ Thick p l w b)
    (xs : List (List A)) (all : ∀ w ∈ xs, Exact p w e) (ne : xs ≠ []) :
    ∃ ys : List (Rel Q), ys.length = xs.length ∧ (∀ m ∈ ys, Realizes p m e) ∧
      Thick p (fold ys) xs.flatten (b^xs.length) := by
  induction xs with
  | nil => contradiction
  | cons w xs ih =>
    obtain ⟨a,c⟩ := List.forall_mem_cons.mp all
    obtain ⟨l,r,t⟩ := floor w a
    by_cases emp : xs = []
    · subst xs
      refine ⟨[l],rfl,by simpa using r,?_⟩
      simpa [fold,Adapter.rightRel] using t
    obtain ⟨ys,yl,rr,th⟩ := ih c emp
    refine ⟨l::ys,by simp [yl],List.forall_mem_cons.mpr ⟨r,rr⟩,?_⟩
    rw [fold,List.flatten_cons,List.length_cons,pow_succ']
    rintro i j ⟨k,ik,kj⟩
    exact (mul_le_mul (t _ _ ik) (th _ _ kj) (pow_nonneg bp.le _) (s.nn w i k)).trans
      (onePath s.toLaw w xs.flatten i k j)

def ProductBound (p : Table A Q) (e : Rel Q) (u : List A) (δ : ℝ) :=
  (∀ i, ∃ k, δ ≤ p u i k ∧ Recurrent e k) ∧
  ∀ i, Recurrent e i → ∃ k, ∀ j, e i j → δ ≤ p u j k

/-- One uniform floor for every idempotent support and every product of L factors. -/
theorem uniformGroup (s : System p qs d) (safe : RealLeaktight p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (e : Rel Q), Idempotent e →
      ∀ (xs : List (List A)), xs.length = size Q → (∀ w ∈ xs, Exact p w e) →
        ProductBound p e xs.flatten δ := by
  obtain ⟨b,bp,b1,h⟩ := uniformFloor s
  refine ⟨b^size Q,pow_pos bp _,pow_le_one₀ bp.le b1,?_⟩
  intro e ie xs len all
  have ne : xs ≠ [] := by
    intro h
    rw [h,List.length_nil] at len
    exact (size_pos Q).ne len
  obtain ⟨ys,yl,ry,t⟩ := chooseLow s e bp (h e) xs all ne
  have eff := jointEffect s safe ie ry (by rw [yl,len])
  rw [len] at t
  constructor
  · intro i
    obtain ⟨k,a,r⟩ := eff.1 i
    exact ⟨k,t i k a,r⟩
  · intro i hi
    obtain ⟨k,z⟩ := eff.2 i hi
    exact ⟨k,fun j ij => t j k (z j ij)⟩

omit [Fintype Q] in
private theorem target (s : System p qs d) (w : List A) (i : Q) : ∃ j, 0 < p w i j := by
  by_contra fail
  have all (j : Q) : p w i j = 0 :=
    le_antisymm (le_of_not_gt (fun h => fail ⟨j,h⟩)) (s.nn w i j)
  have z (xs : List Q) : mass (p w i) xs = 0 := by
    induction xs with
    | nil => rfl
    | cons j js ih => rw [mass,all,ih,zero_add]
  have q := s.unitMass w i
  rw [z] at q
  norm_num at q

private def packet (s : System p qs d) (B : Blocks A (Rel Q)) (δ : ℝ) :
    Blocks A (Rel Q) where
  letters := B.letters
  allLetters := B.allLetters
  labels := B.labels
  allLabels := B.allLabels
  good e w := Idempotent e ∧ Exact p w e ∧ ProductBound p e w δ
  gap e w := Idempotent e ∧ (Exact p w e ∨ ∀ i j, 0 < p w i j ↔ i = j)
  intoGap := by
    intro e xs ne h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ne
    have ie := (h x hx).1
    exact ⟨ie,Or.inl (exactMany s.toLaw ie xs ne (fun w hw => (h w hw).2.1))⟩

omit [Fintype Q] in
private theorem packetLaws (s : System p qs d) (B : Blocks A (Rel Q)) {δ : ℝ}
    (dp : 0 < δ) (d1 : δ ≤ 1) (E : Distance A) (T : Action A (Rel Q) (Test Q) Q)
    (shape : T.same = fun e i j => Recurrent e i ∧ e i j)
    (rows : ∀ w f i, T.val (T.act w f) i = mean (p w i) (T.val f) qs)
    (dual : ∀ x y b, E.dist x y ≤ b ↔ ∀ f, Everywhere T (T.act x f) (T.act y f) b) :
    LocalLaws (packet s B δ) E T (1-δ) := by
  have loop {e : Rel Q} {w : List A} (i : Q) (ex : Exact p w e) (ie : Idempotent e)
      (hi : Recurrent e i) : e i i := by
    obtain ⟨j,jp⟩ := target s w i
    have a := (ex i j).mpr jp
    exact ie.transitive a (hi j a)
  have same {e : Rel Q} (ie : Idempotent e) {i j k : Q} (hi : Recurrent e i)
      (ij : e i j) (ik : e i k) : T.same e j k := by
    rw [shape]
    exact ⟨recurrentMove ie hi ij, ie.transitive (hi j ij) ik⟩
  have keep {w : List A} {e : Rel Q} (hw : (packet s B δ).gap e w)
      {i j k : Q} (ij : e i j) (jk : 0 < p w j k) : e i k := by
    rcases hw with ⟨ie,ex|id⟩
    · exact ie.transitive ij ((ex j k).mpr jk)
    · rwa [← (id j k).mp jk]
  refine ⟨sub_nonneg.mpr d1,fun x y b => (dual x y b).mpr,?_,?_,?_,?_⟩
  · rintro e w ⟨ie,ex,_,col⟩ f b _ osc i j h
    rw [shape] at h
    obtain ⟨hi,ij⟩ := h
    have ii := loop i ex ie hi
    obtain ⟨k,all⟩ := col i hi
    rw [rows,rows]
    apply commonMass qs s.full _ _ _ (s.nn w i) (s.nn w j)
      (s.unitMass w i) (s.unitMass w j) b _ δ dp d1 k (all i ii) (all j ij)
    intro a c ha hc
    exact osc a c (same ie hi ((ex i a).mpr ha) (ie.transitive ij ((ex j c).mpr hc)))
  · intro e u v hu hv f b osc i h
    rw [shape] at h
    obtain ⟨hi,ii⟩ := h
    obtain ⟨a,ha⟩ := target s u i
    obtain ⟨c,hc⟩ := target s v i
    rw [rows,rows]
    apply twoRows qs s.full _ _ _ _ (s.nn u i) (s.nn v i)
      (s.unitMass u i) (s.unitMass v i) b _ a c ha hc
    intro j k hj hk
    exact osc j k (same hu.1 hi (keep hu ii hj) (keep hv ii hk))
  · rintro e w ⟨ie,ex,_⟩ f g b closed i h
    rw [shape] at h
    rw [rows,rows,← avgSub]
    have point (j : Q) (hj : 0 < p w i j) : T.val f j - T.val g j ≤ b := by
      have ij := (ex i j).mpr hj
      exact closed j (same ie h.1 ij ij)
    have z := rowCeiling (f := fun j => T.val f j - T.val g j) qs (s.nn w i) b point
    rwa [s.unitMass,one_mul] at z
  · rintro e w ⟨ie,ex,enter,_⟩ f g b c _ closed every i
    obtain ⟨k,hk,rk⟩ := enter i
    have st : T.same e k k := by rw [shape]; exact ⟨rk,loop k ex ie rk⟩
    have cm := mul_le_mul_of_nonneg_left (closed k st) dp.le
    have z := biasedCeiling (f := fun j => T.val f j - T.val g j) qs
      (s.nn w i) (b+c) (fun j _ => every j) k (s.full k) δ dp hk
    rw [s.unitMass,avgSub] at z
    rw [rows,rows]
    linarith only [cm,z]

omit [Fintype Q] in
/-- If every run of L factors is a packet, K L factors can be treated as exactly
K packets without changing the underlying finite word. -/
theorem packBlocks {L : ℕ} {f g : Lang A}
    (pack : ∀ xs : List (List A), xs.length = L → (∀ w ∈ xs, f w) → g xs.flatten)
    (k : ℕ) (xs : List (List A)) (len : xs.length = L*k) (all : ∀ w ∈ xs, f w) :
    ∃ ys : List (List A), ys.length = k ∧ (∀ w ∈ ys, g w) ∧ xs.flatten = ys.flatten := by
  induction k generalizing xs with
  | zero =>
    rw [Nat.mul_zero,List.length_eq_zero_iff] at len
    subst xs
    exact ⟨[],rfl,by simp,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ] at len
    have head : g (xs.take L).flatten :=
      pack _ (List.length_take_of_le (by omega)) (fun w h => all w (List.mem_of_mem_take h))
    obtain ⟨ys,yl,yg,eq⟩ := ih (xs.drop L) (by rw [List.length_drop]; omega)
      (fun w h => all w (List.mem_of_mem_drop h))
    refine ⟨(xs.take L).flatten::ys,by simp [yl],List.forall_mem_cons.mpr ⟨head,yg⟩,?_⟩
    rw [List.flatten_cons,← eq,← List.flatten_append,List.take_append_drop]

/-- A common shielding length for the ordinary support forest. Neither a
stabilization forest nor the algebraic characterization is needed. -/
theorem window (s : System p qs d) (safe : Sem.RealLeaktight p) (B : Blocks A (Graph.Rel Q))
    (good : ∀ z w, B.good z w → Graph.Idempotent z ∧ Lower.Exact p w z)
    (gap : ∀ z w, B.gap z w → Lower.Exact p w z ∨ (∀ i j, 0 < p w i j ↔ i = j)) :
    ∃ E : Distance A, Window B E ∧ ∀ x y (f : Test Q) i,
      mean (p x i) f.val qs - mean (p y i) f.val qs ≤ E.dist x y := by
  let same := fun (z : Rel Q) (i j : Q) => Recurrent z i ∧ z i j
  obtain ⟨E,T,valEq,relEq,evalRow,dual⟩ := makeModel s.toLaw s.start s.unit same
  obtain ⟨δ,dp,d1,group⟩ := uniformGroup s safe
  have law := packetLaws s B dp d1 E T relEq evalRow dual
  have shield := window_of_local law (geometric (sub_nonneg.mpr d1) (by linarith))
  refine ⟨E,?_,?_⟩
  · intro t ht
    obtain ⟨K,kp,win⟩ := shield t ht
    have n := size_pos Q
    refine ⟨size Q*K,kp.trans (Nat.le_mul_of_pos_left _ n),?_⟩
    intro z xs ys xl yl xg yg u v hu hv
    have pos : 0 < xs.length := by rw [xl]; exact Nat.mul_pos n (by omega)
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil xs (List.ne_nil_of_length_pos pos)
    have iz := (good _ _ (xg a ha)).1
    have pack (ws : List (List A)) (len : ws.length = size Q) (all : ∀ w ∈ ws, B.good z w) :
        (packet s B δ).good z ws.flatten := by
      have ex : ∀ w ∈ ws, Exact p w z := fun w h => (good _ _ (all w h)).2
      have ne := List.ne_nil_of_length_pos (show 0 < ws.length by omega)
      exact ⟨iz,exactMany s.toLaw iz ws ne ex,group z iz ws len ex⟩
    obtain ⟨ls,ll,gl,el⟩ := packBlocks pack K xs xl xg
    obtain ⟨rs,rl,gr,er⟩ := packBlocks pack K ys yl yg
    rw [el,er]
    exact win z ls rs ll rl gl gr u v ⟨iz,gap z u hu⟩ ⟨iz,gap z v hv⟩
  · intro x y f i
    have h := (dual x y _).mp le_rfl f i
    rw [evalRow,evalRow,valEq] at h
    exact h

end
end LT.Simon


namespace LT.Adapter
open Graph Lower
variable {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

private theorem allRel (s : System p qs d) :
    ∃ ds : List (Rel Q), ∀ r, r ∈ ds := by
  obtain ⟨xs,hx⟩ := relationsListed qs s.full
  exact ⟨xs.map Prod.fst, fun r => List.mem_map.mpr ⟨(r,r),hx _,rfl⟩⟩

private def lab (p : Table A Q) (a : A) := supp p [a]

/-- Ordinary Simon trees, with no stabilization of an idempotent label. -/
private theorem toSimple (s : System p qs d) (a : FT.Alg (Rel Q))
    (ma : a.mul = comp) (sa : a.sharp = id) (B : Blocks A (Rel Q))
    (child : ∀ z w, Idempotent z → Exact p w z → B.good z w)
    {h : Nat} {ts : List (Rel Q)} {z : Rel Q} (t : FT.Tree a h ts z) :
    ∀ w : List A, w.map (lab p) = ts → Tree B h w ∧ Exact p w z := by
  induction t with
  | leaf h x =>
    intro w eq
    cases w with
    | nil => simp at eq
    | cons b w =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      refine ⟨?_,fun _ _ => Iff.rfl⟩
      cases h with
      | zero => exact .inr ⟨b,rfl⟩
      | succ h => exact .inl (.inr ⟨b,rfl⟩)
  | @bin h u v x y _ _ left right =>
    intro w eq
    obtain ⟨b,c,hb,hc,rfl⟩ := splitMap (lab p) u v w eq
    obtain ⟨bx,ex⟩ := left b hb
    obtain ⟨cy,ey⟩ := right c hc
    rw [ma]
    exact ⟨.inr (.inl ⟨b,c,bx,cy,rfl⟩),exactProd s.toLaw ex ey⟩
  | @wide h u v mid e he _ _ ne _ left right middle =>
    intro w eq
    obtain ⟨b,t,hb,ht,rfl⟩ := splitMap (lab p) u (mid.flatten ++ v) w eq
    obtain ⟨m,c,hm,hc,rfl⟩ := splitMap (lab p) mid.flatten v t ht
    obtain ⟨ms,rfl,heq⟩ := splitBlocks (lab p) mid m hm
    rw [ma] at he
    have hi := idemOf he
    have kids (x : List A) (hx : x ∈ b::(ms++[c])) : Tree B h x ∧ Exact p x e := by
      simp at hx
      rcases hx with rfl|mx|rfl
      · exact left _ hb
      · have mem : x.map (lab p) ∈ mid := heq ▸ List.mem_map.mpr ⟨x,mx,rfl⟩
        exact middle _ mem x rfl
      · exact right _ hc
    have nz : ms ≠ [] := fun en => ne (by rw [← heq,en]; rfl)
    have ee : b ++ (ms.flatten ++ c) = (b::(ms++[c])).flatten := by simp
    rw [sa]
    refine ⟨.inr (.inr ⟨e,b::(ms++[c]),?_,?_,ee⟩),?_⟩
    · simp only [List.length_cons,List.length_append]
      have m := List.length_pos_iff.mpr nz
      omega
    · intro x m
      exact ⟨child _ _ hi (kids x m).2,(kids x m).1⟩
    · rw [ee]
      exact exactMany s.toLaw hi _ (by simp) (fun x m => (kids x m).2)

theorem simpleTrees (s : System p qs d) :
    ∃ B : Blocks A (Rel Q), (∀ z w, B.good z w ↔ Idempotent z ∧ Exact p w z) ∧
      (∀ z w, B.gap z w ↔ Exact p w z) ∧ (∃ h, ∀ w, Tree B h w) := by
  obtain ⟨ds,full⟩ := allRel s
  let a : FT.Alg (Rel Q) :=
    ⟨Eq,comp,id,assocRel,leftRel,rightRel,ds,full,fun _ h => h,fun _ h => h,fun _ h => h⟩
  let kids (z : Rel Q) (w : List A) := Idempotent z ∧ Exact p w z
  have g (z : Rel Q) (xs : List (List A)) (ne : xs ≠ []) (k : ∀ x ∈ xs, kids z x) :
      Exact p xs.flatten z := by
    obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil xs ne
    exact exactMany s.toLaw (k x h).1 _ ne (fun y m => (k y m).2)
  let B : Blocks A (Rel Q) :=
    ⟨s.alphabet,s.finiteAlphabet,ds,full,kids,fun z w => Exact p w z,g⟩
  obtain ⟨H,all⟩ := FT.bounded a
  refine ⟨B,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,H,?_⟩
  intro w
  by_cases h : w = []
  · subst w
    cases H with
    | zero => exact .inl rfl
    | succ _ => exact .inl (.inl rfl)
  · obtain ⟨z,hz⟩ := all (w.map (lab p)) (by simpa using h)
    exact (toSimple s a rfl rfl B (fun _ _ i e => ⟨i,e⟩) hz w rfl).1

end LT.Adapter

namespace LT.Simon
open Graph Lower
variable {A Q : Type} [Fintype Q] {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

theorem simpleUniform (s : System p qs d) (safe : Sem.RealLeaktight p) :
    ∃ E : Distance A, Uniform E ∧
      ∀ x y (f : Test Q) i, mean (p x i) f.val qs - mean (p y i) f.val qs ≤ E.dist x y := by
  obtain ⟨B,k,g,h⟩ := Adapter.simpleTrees s
  obtain ⟨E,w,r⟩ := window s safe B (fun z x hz => (k z x).mp hz)
    (fun z x hz => Or.inl ((g z x).mp hz))
  refine ⟨E,uniform_of_tree ?_ w h,r⟩
  intro z
  let f := fun R : Rel Q => ∀ i j, z i j ↔ R i j
  have e : B.gap z = (fun x => f (supp p x)) :=
    funext fun x => propext (g z x)
  rw [e]
  exact recognizeSupport qs s.full (supp p)
    (fun x a i j => by rw [LT.Poly.suppCat s]; rfl) f

theorem simpleRegular (s : System p qs d) (safe : Sem.RealLeaktight p)
    (i : Q) (F : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    Sem.RealSeparates (fun w => mean (p w i) (indicator F).val qs) x y := by
  obtain ⟨_,u,read⟩ := simpleUniform s safe
  exact threshold u _ (fun a b => read a b (indicator F) i) x y hy

theorem simpleMatrix (s : System p qs d) (safe : Sem.RealLeaktight p) :
    Sem.RealMatrixApprox p := by
  obtain ⟨E,u,read⟩ := simpleUniform s safe
  classical
  intro t ht
  obtain ⟨M,rep,_,near⟩ := u t ht
  refine ⟨M,fun q => p (rep q),?_⟩
  intro w i j
  have a (v : List A) : mean (p v i) (indicator (fun x => x = j)).val qs = p v i j := by
    apply (Certificate.singletonMean qs s.nodup (p v i) _ j ?_ ?_).1 (s.full j)
    · simp [indicator]
    · intro k ne; simp [indicator,ne]
  have b (x y : List A) : p x i j - p y i j ≤ E.dist x y := by
    simpa only [a] using read x y (indicator (fun x => x=j)) i
  rw [abs_lt]
  have l := (b w _).trans_lt (near w).1
  have r := (b _ w).trans_lt (near w).2
  exact ⟨by linarith,l⟩

end LT.Simon


namespace LT.Prof
open Topology
noncomputable section
variable {A : Type} {X : Type*} [TopologicalSpace X] [Monoid X]

/-- Separation by continuous homomorphisms to finite discrete monoids. -/
def Residual (X : Type*) [TopologicalSpace X] [Monoid X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ (S : Type) (_ : Monoid S) (_ : Fintype S)
    (p : X →* S), (∀ s, IsOpen {u | p u = s}) ∧ p x ≠ p y

def liftLetters (f : A → X) (w : List A) : X := (w.map f).prod
def graphLift (f : A → X) : Set (E A × X) :=
  closure (Set.range fun w => (emb w, liftLetters f w))

private theorem extendsPoint (f : A → X) (res : Residual X)
    (z : E A) {x y : X} (hx : (z,x) ∈ graphLift f) (hy : (z,y) ∈ graphLift f) :
    x = y := by
  by_contra ne
  obtain ⟨S,ms,fs,p,c,d⟩ := res x y ne
  let t : Test A := ⟨S,ms,fs,fun w => p (liftLetters f w),
    by simp [liftLetters],fun u v => by simp [liftLetters]⟩
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := ⟨rfl⟩
  have cp : Continuous (show X → t.S from fun a => p a) := by
    rw [continuous_def]
    intro s _
    have eq : (fun a => (p a : t.S)) ⁻¹' s = ⋃ b ∈ s, {a | p a = b} := by
      ext; simp
    rw [eq]
    exact isOpen_biUnion (fun a _ => c a)
  have close : IsClosed {a : E A × X | a.1 t = p a.2} :=
    isClosed_eq ((continuous_apply t).comp continuous_fst) (cp.comp continuous_snd)
  have incl : graphLift f ⊆ {a : E A × X | a.1 t = p a.2} := by
    apply closure_minimal _ close
    rintro _ ⟨w,rfl⟩; rfl
  exact d ((show z t = p x from incl hx).symm.trans (incl hy))

def FreeMap (f : A → X) (F : E A → X) : Prop :=
  ContinuousOn F (K A) ∧ F 1 = 1 ∧
  (∀ z ∈ K A, ∀ y ∈ K A, F (z*y) = F z * F y) ∧
  (∀ a : A, F (emb [a]) = f a)

theorem freeWord {f : A → X} {F : E A → X} (h : FreeMap f F) (w : List A) :
    F (emb w) = liftLetters f w := by
  induction w with
  | nil => rw [embOne,h.2.1]; simp [liftLetters]
  | cons a w ih =>
    rw [show a::w = [a]++w by rfl,embMul,h.2.2.1 _ (inside _) _ (inside _),h.2.2.2,ih]
    simp [liftLetters]

theorem freeUnique [T2Space X] {f : A → X} {F G : E A → X}
    (u : FreeMap f F) (v : FreeMap f G) : Set.EqOn F G (K A) := by
  have closed := (u.1.prodMk v.1).preimage_isClosed_of_isClosed
    (show IsClosed (K A) from isClosed_closure) isClosed_diagonal
  intro z hz
  refine (closure_minimal (s := Set.range emb) ?_ closed hz).2
  rintro _ ⟨w,rfl⟩
  exact ⟨inside w,(freeWord u w).trans (freeWord v w).symm⟩

theorem free [CompactSpace X] [T2Space X] [ContinuousMul X] (res : Residual X)
    (f : A → X) :
    ∃ F : E A → X, FreeMap f F ∧ ∀ G, FreeMap f G → Set.EqOn F G (K A) := by
  have cl : IsClosed (graphLift f) := isClosed_closure
  have contain : K A ⊆ Prod.fst '' graphLift f := by
    apply closure_minimal _ (cl.isCompact.image continuous_fst).isClosed
    rintro _ ⟨w,rfl⟩
    exact ⟨_,subset_closure ⟨w,rfl⟩,rfl⟩
  have pick (z : E A) : ∃ x : X, z ∈ K A → (z,x) ∈ graphLift f := by
    by_cases h : z ∈ K A
    · obtain ⟨⟨a,x⟩,m,rfl⟩ := contain h
      exact ⟨x,fun _ => m⟩
    · exact ⟨1,fun b => False.elim (h b)⟩
  choose F good using pick
  have equal (w : List A) : F (emb w) = liftLetters f w :=
    extendsPoint f res _ (good _ (inside w)) (subset_closure ⟨w,rfl⟩)
  suffices ok : FreeMap f F from ⟨F,ok,fun _ h => freeUnique ok h⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
    intro t ht
    let B := graphLift f ∩ Prod.snd ⁻¹' t
    have eq : (K A).domRestrict F ⁻¹' t =
        (Subtype.val : K A → E A) ⁻¹' (Prod.fst '' B) := by
      ext z
      constructor
      · exact fun h => ⟨(z.val,F z.val),⟨good _ z.property,h⟩,rfl⟩
      · rintro ⟨⟨a,x⟩,⟨m,mx⟩,e⟩
        change a = z.val at e
        subst a
        change F z.val ∈ t
        rw [extendsPoint f res _ (good _ z.property) m]
        exact mx
    rw [eq]
    exact (((cl.inter (ht.preimage continuous_snd)).isCompact.image
      continuous_fst).isClosed).preimage continuous_subtype_val
  · rw [← embOne,equal]; simp [liftLetters]
  · intro z hz y hy
    let D := Set.range (fun w : List A => (emb w,liftLetters f w))
    have h : Set.MapsTo (fun p : (E A × X) × (E A × X) => p.1*p.2) (D ×ˢ D) D := by
      rintro ⟨_,_⟩ ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
      exact ⟨u++v,Prod.ext (embMul u v) (by simp [liftLetters])⟩
    have hc := h.closure continuous_mul
    rw [closure_prod_eq] at hc
    exact extendsPoint f res _ (good _ (mulMem hz hy))
      (hc (x:=((z,F z),(y,F y))) ⟨good _ hz,good _ hy⟩)
  · intro a; rw [equal]; simp [liftLetters]

end
end LT.Prof

namespace LT.Prof
noncomputable section

def words (A : Type) : Submonoid (E A) where
  carrier := K A
  one_mem' := by rw [← embOne]; exact inside []
  mul_mem' := fun a b => mulMem a b

variable {A : Type} {X : Type*} [TopologicalSpace X] [Monoid X]
def letter (a : A) : words A := ⟨emb [a],inside _⟩

instance wordCompact (A : Type) : CompactSpace (words A) :=
  isCompact_iff_compactSpace.mp (show IsCompact (K A) from isClosed_closure.isCompact)

theorem wordResidual (A : Type) : Residual (words A) := by
  intro x y ne
  obtain ⟨t,diff⟩ : ∃ t, x.val t ≠ y.val t := by
    by_contra! h
    exact ne (Subtype.ext (funext h))
  let p : words A →* t.S := {
    toFun := fun z => z.val t
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have cp : Continuous p := (continuous_apply t).comp continuous_subtype_val
  exact ⟨t.S,t.mon,t.fin,p,fun s => (isOpen_discrete ({s} : Set t.S)).preimage cp,diff⟩

theorem universal [T2Space X] [CompactSpace X] [ContinuousMul X] (sep : Residual X)
    (f : A → X) : ∃! F : words A →* X, Continuous F ∧ ∀ a, F (letter a) = f a := by
  classical
  obtain ⟨g,ok,uniqueG⟩ := free sep f
  let F : words A →* X := {
    toFun := fun z => g z.val
    map_one' := ok.2.1
    map_mul' := fun z y => ok.2.2.1 z.val z.property y.val y.property }
  refine ⟨F,⟨continuousOn_iff_continuous_domRestrict.mp ok.1,ok.2.2.2⟩,?_⟩
  rintro G ⟨c,e⟩
  let G' := fun z : E A => if h : z ∈ K A then G ⟨z,h⟩ else 1
  have eq (z : E A) (h : z ∈ K A) : G' z = G ⟨z,h⟩ := dite_eq_left h
  have hg : FreeMap f G' := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have r : (K A).domRestrict G' = (fun z => G ⟨z.val,z.property⟩) :=
        funext fun z => eq _ z.property
      rw [r]; exact c
    · exact (eq _ (words A).one_mem).trans G.map_one
    · intro x hx y hy
      rw [eq _ (mulMem hx hy),eq _ hx,eq _ hy]
      exact G.map_mul ⟨x,hx⟩ ⟨y,hy⟩
    · intro a; rw [eq _ (inside _)]; exact e a
  exact MonoidHom.ext (fun z => (eq _ z.property).symm.trans (uniqueG G' hg z.property).symm)

end
end LT.Prof

namespace LT.Quant
open LT.Probe MeasureTheory
noncomputable section
variable {I Ω A Q S : Type}

/-- Project onto a finite family of measurable failure events. The weights are
the probabilities of attained outcome vectors. They do not require a measure
on arbitrary subsets of the tape space. -/
theorem measurableSignatures [Finite I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : I → Set Ω)
    (meas : ∀ i, MeasurableSet (bad i)) :
    ∃ (T : Type) (_ : Fintype T) (w : T → ℝ) (rep : T → Ω),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t = 1) ∧
      ∀ i, ∑ t, w t * bit (rep t ∈ bad i) = μ.real (bad i) := by
  classical
  let sig : Ω → I → Prop := fun o i => o ∈ bad i
  let T := Set.range sig
  let f : Ω → T := Set.rangeFactorization sig
  let : Fintype T := Fintype.ofFinite T
  have onto : Function.Surjective f := Set.rangeFactorization_surjective
  let rep := Function.surjInv onto
  let cell (t : T) := {o | f o = t}
  have mf (t : T) : MeasurableSet (cell t) := by
    have e : cell t = ⋂ i, {o | (o ∈ bad i) ↔ t.val i} := by
      ext o
      simp only [cell,Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun h i => Iff.of_eq (congrFun (congrArg Subtype.val h) i),
        fun h => Subtype.ext (funext fun i => propext (h i))⟩
    rw [e]
    apply MeasurableSet.iInter
    intro i
    by_cases a : t.val i
    · simpa [a] using meas i
    · simp only [a,iff_false]
      exact (meas i).compl
  have partition (s : Set Ω) (hs : MeasurableSet s) :
      μ.real s = ∑ t : T, μ.real (s ∩ cell t) := by
    have eq : s = ⋃ t ∈ (Finset.univ : Finset T), s ∩ cell t := by
      ext o
      simp only [Set.mem_iUnion,Finset.mem_univ,Set.mem_inter_iff,cell,Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨f o,trivial,h,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩
    calc
      _ = μ.real (⋃ t ∈ (Finset.univ : Finset T), s ∩ cell t) := congrArg μ.real eq
      _ = _ := measureReal_biUnion_finset (f:=fun t => s ∩ cell t)
        (fun i _ j _ h => Set.disjoint_left.mpr (fun _ a b =>
          h ((show f _ = i from a.2).symm.trans b.2)))
        (fun t _ => hs.inter (mf t))
  refine ⟨T,inferInstance,fun t => μ.real (cell t),rep,fun t => measureReal_nonneg,?_,?_⟩
  · simpa using (partition Set.univ MeasurableSet.univ).symm
  · intro i
    rw [partition _ (meas i)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have fixed (o : Ω) (h : o ∈ cell t) : o ∈ bad i ↔ rep t ∈ bad i := by
      have r : f (rep t) = t := Function.surjInv_eq onto t
      exact Iff.of_eq (congrFun (congrArg Subtype.val
        ((show f o = t from h).trans r.symm)) i)
    by_cases ht : rep t ∈ bad i
    · have eq : bad i ∩ cell t = cell t :=
        Set.inter_eq_right.mpr (fun o h => (fixed o h).mpr ht)
      simp [eq,bit,ht]
    · have eq : bad i ∩ cell t = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun o h => ht ((fixed o h.2).mp h.1))
      simp [eq,bit,ht]

/-- A measurable tape. Only the events whose probabilities are used need to
be measurable, and only at the given finite horizon. -/
structure MeasureRecorder (A Q S Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  run : Ω → List (Event A Q) → S
  step : Ω → ℕ → S → Event A Q → S
  read : Ω → ℕ → S → ℝ
  snoc : ∀ o x a, run o (x ++ [a]) = step o x.length (run o x) a

variable [Fintype Q] {p : List A → Q → Q → ℝ} {ε β : ℝ} {H B : ℕ}

def measuredBound [MeasurableSpace Ω] (μ : Measure Ω) (β : ℝ) (s : Set Ω) :=
  MeasurableSet s ∧ μ.real s ≤ β

def MeasureReliable [MeasurableSpace Ω] (p : List A → Q → Q → ℝ) (ε β : ℝ) (H : ℕ)
    (R : MeasureRecorder A Q S Ω) : Prop :=
  (∀ x, x.length ≤ H → measuredBound R.law β
    {o | ¬ |R.read o x.length (R.run o (pre Q x))| ≤ ε}) ∧
  ∀ x i j z, x.length + 1 + z.length ≤ H → measuredBound R.law β
    {o | ¬ |p (erase x) i j/Fintype.card Q -
      R.read o (x.length + 1 + z.length) (R.run o (pre Q x ++ Sum.inr (i,j) :: z))| ≤ ε}

def MeasureFeasible (p : List A → Q → Q → ℝ) (ε β : ℝ) (H B : ℕ) : Prop :=
  ∃ (S Ω : Type) (_ : Fintype S) (_ : MeasurableSpace Ω) (R : MeasureRecorder A Q S Ω),
    MeasureReliable p ε β H R ∧ Fintype.card S ≤ 2^B

theorem reduceMeasure [Finite A] [MeasurableSpace Ω] (R : MeasureRecorder A Q S Ω)
    (ok : MeasureReliable p ε β H R) :
    ∃ (T : Type) (_ : Fintype T) (M : Recorder A Q S T) (rep : T → Ω),
      M.run = (fun t => R.run (rep t)) ∧ M.step = (fun t => R.step (rep t)) ∧
      M.read = (fun t => R.read (rep t)) ∧ LiveReliable p ε β H M := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let X := Short (Option A) H
  let Z := Short (Event A Q) H
  let : Finite X := shortFinite _ H
  let : Finite Z := shortFinite _ H
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Z := Fintype.ofFinite Z
  let I := X ⊕ {u : X × Q × Q × Z // u.1.val.length+1+u.2.2.2.val.length ≤ H}
  let bad : I → Set Ω
    | .inl x => {o | ¬ |R.read o x.val.length (R.run o (pre Q x.val))| ≤ ε}
    | .inr ⟨(x,i,j,z),_⟩ => {o | ¬ |p (erase x.val) i j/Fintype.card Q -
        R.read o (x.val.length+1+z.val.length)
          (R.run o (pre Q x.val ++ Sum.inr (i,j) :: z.val))| ≤ ε}
  have meas : ∀ i, MeasurableSet (bad i) := by
    rintro (x | ⟨⟨x,i,j,z⟩,hx⟩)
    · exact (ok.1 x.val x.property).1
    · exact (ok.2 x.val i j z.val hx).1
  let _ := R.prob
  obtain ⟨T,fT,w,rep,nn,total,eq⟩ := measurableSignatures R.law bad meas
  let M : Recorder A Q S T :=
    { μ := w
      nn := nn
      total := total
      run := fun t => R.run (rep t)
      step := fun t => R.step (rep t)
      read := fun t => R.read (rep t)
      snoc := fun t => R.snoc (rep t) }
  refine ⟨T,fT,M,rep,rfl,rfl,rfl,?_,?_⟩
  · intro x hx
    exact (eq (.inl ⟨x,hx⟩)).trans_le (ok.1 x hx).2
  · intro x i j z hx
    exact (eq (.inr ⟨(⟨x,by omega⟩,i,j,⟨z,by omega⟩),hx⟩)).trans_le (ok.2 x i j z hx).2

/-- Conversely, finite weights can be represented by a probability measure
on the discrete tape with exactly the same event probabilities. -/
theorem discreteTape [Fintype Ω] (w : Ω → ℝ) (nn : ∀ o, 0 ≤ w o) (mass : ∑ o, w o = 1) :
    ∃ (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∀ s : Set Ω, MeasurableSet s ∧ μ.real s = ∑ o, w o * bit (o ∈ s) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  let μ : Measure Ω := Measure.sum (fun o => ENNReal.ofReal (w o) • Measure.dirac o)
  have eq (s : Set Ω) : μ s = ENNReal.ofReal (∑ o, w o * bit (o ∈ s)) := by
    have ms : MeasurableSet s := MeasurableSpace.measurableSet_top
    unfold μ
    rw [Measure.sum_apply _ ms,tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun o _ => mul_nonneg (nn o) (bit_ge _))]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [smul_apply,Measure.dirac_apply' o ms]
    by_cases h : o ∈ s <;> simp [h,bit]
  refine ⟨⊤,μ,⟨by simpa [bit,mass] using eq Set.univ⟩,
    fun s => ⟨MeasurableSpace.measurableSet_top,?_⟩⟩
  rw [measureReal_def,eq,ENNReal.toReal_ofReal (Finset.sum_nonneg
    (fun o _ => mul_nonneg (nn o) (bit_ge _)))]

theorem liveToMeasure (h : LiveFeasible p ε β H B) : MeasureFeasible p ε β H B := by
  obtain ⟨S,Ω,fS,fΩ,M,acc,sz⟩ := h
  obtain ⟨m,μ,prob,eq⟩ := discreteTape M.μ M.nn M.total
  let R : MeasureRecorder A Q S Ω :=
    { law := μ
      prob := prob
      run := M.run
      step := M.step
      read := M.read
      snoc := M.snoc }
  refine ⟨S,Ω,fS,m,R,⟨?_,?_⟩,sz⟩
  · intro x hx
    exact ⟨(eq _).1,(eq _).2.trans_le (acc.1 x hx)⟩
  · intro x i j z hx
    exact ⟨(eq _).1,(eq _).2.trans_le (acc.2 x i j z hx)⟩

theorem measureFeasibleIff [Finite A] : MeasureFeasible p ε β H B ↔ LiveFeasible p ε β H B := by
  refine ⟨?_,liveToMeasure⟩
  rintro ⟨S,Ω,fS,m,R,ok,size⟩
  obtain ⟨T,fin,M,_,_,_,_,acc⟩ := reduceMeasure R ok
  exact ⟨S,T,fS,fin,M,acc,size⟩

variable [Fintype A] [Nonempty Q] [DecidableEq Q]

/-- Ordinary probability spaces give the same uniform comparison for
the minimum number of persistent bits. -/
theorem measureLeastCost (P : A → Matrix Q Q ℝ) (ok : Input.Stochastic P)
    (bad : ¬Sem.RealLeaktight (Input.table P)) (he : 0 < ε)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ H : ℕ, 0 < H → ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      ∃ B, IsLeast {b | MeasureFeasible (Input.table P) ε β H b} B ∧
        rate H β ≤ D*(1+(B:ℝ)) ∧ 1+(B:ℝ) ≤ D*rate H β := by
  simp only [measureFeasibleIff]
  exact leastCost P ok bad he tiny

theorem measureSafeMemory (P : A → Matrix Q Q ℝ) (ok : Input.Stochastic P)
    (safe : Sem.RealLeaktight (Input.table P)) (he : 0 < ε) :
    ∃ B, ∀ H : ℕ, ∀ β : ℝ, 0 ≤ β → MeasureFeasible (Input.table P) ε β H B := by
  simp only [measureFeasibleIff]
  exact safeMemory P ok safe he

theorem measureExactLower (P : A → Matrix Q Q ℝ) (ok : Input.Stochastic P)
    {l e : Graph.Rel Q} {h : ℕ} (d : Paths.Depth (Input.table P) h l e)
    (il : Graph.Idempotent l) (ie : Graph.Idempotent e) (bad : ¬Graph.NoLeak l e)
    (tiny : ε ≤ 1/(256*(Fintype.card Q : ℝ)^2)) :
    ∃ K : ℕ, ∀ H B, MeasureFeasible (Input.table P) ε 0 (H+1) B →
      Nat.log 2 H ≤ B + h * Nat.log 2 (Nat.log 2 H+1) + K := by
  simp only [measureFeasibleIff]
  exact exactLiveLower P ok d il ie bad tiny
end
end LT.Quant
/-! ### Aperiodic word maps, star-free languages and support separators -/
namespace LT.SF
noncomputable section

variable {A M : Type}

inductive Expr : (List A → Prop) → Prop where
  | empty : Expr (fun _ => False)
  | eps : Expr (fun w => w = [])
  | atom (a : A) : Expr (fun w => w = [a])
  | union {L R : Lang A} : Expr L → Expr R → Expr (fun w => L w ∨ R w)
  | compl {L : Lang A} : Expr L → Expr (fun w => ¬L w)
  | cat {L R : Lang A} : Expr L → Expr R → Expr (LT.cat L R)

theorem Expr.congr {L R : Lang A} (e : Expr L) (h : ∀ w, L w ↔ R w) : Expr R :=
  (show L = R from funext fun w => propext (h w)) ▸ e

theorem Expr.inter {L R : Lang A} (e : Expr L) (f : Expr R) : Expr (fun w => L w ∧ R w) :=
  (e.compl.union f.compl).compl.congr (by intro w; simp)

theorem anyWord : Expr (A:=A) (fun _ => True) := Expr.empty.compl.congr (by simp)

theorem constant (P : Prop) : Expr (A:=A) (fun _ => P) := by
  by_cases h : P
  · exact anyWord.congr (by simp [h])
  · exact Expr.empty.congr (by simp [h])

theorem indexed [Finite M] (f : M → Lang A) (e : ∀ m, Expr (f m)) :
    Expr (fun w => ∃ m, f m w) := by
  classical
  let _ := Fintype.ofFinite M
  have aux (s : Finset M) : Expr (fun w => ∃ m ∈ s, f m w) := by
    induction s using Finset.induction_on with
    | empty => exact Expr.empty.congr (by simp)
    | @insert x s _ ih => exact ((e x).union ih).congr (by intro w; simp)
  simpa using aux Finset.univ

def over (s : A → Prop) (w : List A) := ∀ a ∈ w, s a

theorem overExpr [Finite A] (s : A → Prop) : Expr (over s) := by
  have e (a : A) : Expr (fun w => ¬s a ∧ a ∈ w) := by
    refine (constant (¬s a)).inter ?_
    apply (anyWord.cat ((Expr.atom a).cat anyWord)).congr
    intro w
    constructor
    · rintro ⟨u,_,_,⟨_,v,rfl,_,rfl⟩,rfl⟩
      simp
    · intro h
      obtain ⟨u,v,rfl⟩ := List.append_of_mem h
      exact ⟨u,a::v,trivial,⟨[a],v,rfl,trivial,rfl⟩,rfl⟩
  apply (indexed _ e).compl.congr
  intro w
  unfold over
  constructor
  · intro h a m
    exact Classical.byContradiction (fun n => h ⟨a,n,m⟩)
  · rintro h ⟨a,n,m⟩; exact n (h a m)

@[simp] theorem overNil (s : A → Prop) : over s [] := by simp [over]
@[simp] theorem overCons (s : A → Prop) (a : A) (w : List A) :
    over s (a::w) ↔ s a ∧ over s w := by simp [over]
@[simp] theorem overAppend (s : A → Prop) (u v : List A) :
    over s (u++v) ↔ over s u ∧ over s v := by simp [over,or_imp,forall_and]

def omitLetter (s : A → Prop) (c : A) (a : A) := s a ∧ a ≠ c

theorem firstCut {s : A → Prop} (c : A) {w : List A} (h : over s w) :
    over (omitLetter s c) w ∨
    ∃ x y, over (omitLetter s c) x ∧ over s y ∧ w = x++c::y := by
  induction w with
  | nil => exact .inl (overNil _)
  | cons a w ih =>
    obtain ⟨sa,sw⟩ := (overCons ..).mp h
    by_cases eq : a = c
    · exact .inr ⟨[],w,overNil _,sw,by simp [eq]⟩
    have e : omitLetter s c a := ⟨sa,eq⟩
    rcases ih sw with all | ⟨x,y,hx,hy,rfl⟩
    · exact .inl ((overCons ..).mpr ⟨e,all⟩)
    · exact .inr ⟨a::x,y,(overCons ..).mpr ⟨e,hx⟩,hy,rfl⟩

theorem firstUnique {s : A → Prop} {c : A} {x y u v : List A}
    (a : over (omitLetter s c) x) (b : over (omitLetter s c) y)
    (eq : x++c::u = y++c::v) : x = y ∧ u = v := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons d y =>
      exact False.elim (((overCons ..).mp b).1.2 (List.cons.inj eq).1.symm)
  | cons d x ih =>
    cases y with
    | nil => exact False.elim (((overCons ..).mp a).1.2 (List.cons.inj eq).1)
    | cons e y =>
      obtain ⟨f,g⟩ := List.cons.inj eq
      obtain ⟨k,r⟩ := ih ((overCons ..).mp a).2 ((overCons ..).mp b).2 g
      exact ⟨by rw [f,k],r⟩

/-- A code letter stands for a delimiter-free word followed by c. -/
inductive Decode (p : List A → M) (s : A → Prop) (c : A) :
    List M → List A → Prop where
  | nil : Decode p s c [] []
  | cons {x v t} : over (omitLetter s c) x → Decode p s c t v →
      Decode p s c (p x::t) (x++c::v)

variable {p : List A → M} {s : A → Prop} {c : A} {x y : List A} {t u : List M}

theorem Decode.unique (d : Decode p s c t x) (f : Decode p s c u y) (e : x = y) : t = u := by
  induction d generalizing y u with
  | nil =>
    cases f with
    | nil => rfl
    | cons => simp at e
  | cons a _ ih =>
    cases f with
    | nil => simp at e
    | cons b h =>
      obtain ⟨rfl,eq⟩ := firstUnique a b e
      rw [ih h eq]

theorem Decode.append (d : Decode p s c t x) (f : Decode p s c u y) :
    Decode p s c (t++u) (x++y) := by
  induction d with
  | nil => exact f
  | cons a _ ih =>
    rw [List.cons_append,List.append_assoc,List.cons_append]
    exact .cons a ih

theorem Decode.split (d : Decode p s c (t++u) x) :
    ∃ a b, x = a++b ∧ Decode p s c t a ∧ Decode p s c u b := by
  induction t generalizing x with
  | nil => exact ⟨[],x,rfl,.nil,d⟩
  | cons i t ih =>
    cases d with
    | @cons a b _ h f =>
      obtain ⟨l,r,rfl,d1,d2⟩ := ih f
      exact ⟨a++c::l,r,by simp,.cons h d1,d2⟩

theorem Decode.good (d : Decode p s c t x) (sc : s c) : over s x := by
  induction d with
  | nil => simp
  | cons a _ ih =>
    exact (overAppend ..).mpr ⟨fun b h => (a b h).1,(overCons ..).mpr ⟨sc,ih⟩⟩

theorem Decode.ending (d : Decode p s c t x) : x = [] ∨ ∃ y, x = y++[c] := by
  induction d with
  | nil => exact .inl rfl
  | @cons a b t _ _ ih =>
    right
    rcases ih with rfl | ⟨z,rfl⟩
    · exact ⟨a,rfl⟩
    · exact ⟨a++c::z,by simp⟩

theorem terminate (p : List A → M) (c : A) (h : over s x) :
    ∃ t, Decode p s c t (x++[c]) := by
  generalize ndef : x.length = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases firstCut c h with ok | ⟨a,b,ab,g,rfl⟩
    · exact ⟨_,.cons ok .nil⟩
    · obtain ⟨t,d⟩ := ih b.length (by simp at ndef; omega) g rfl
      rw [List.append_assoc,List.cons_append]
      exact ⟨_,.cons ab d⟩

theorem lastCut (p : List A → M) (c : A) (h : over s x) :
    ∃ t u v, Decode p s c t u ∧ over (omitLetter s c) v ∧ x = u++v := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨[],[],[],.nil,overNil _,rfl⟩
  | append_singleton x a ih =>
    obtain ⟨hx,ha⟩ := (overAppend ..).mp h
    by_cases eq : a = c
    · subst a
      obtain ⟨t,d⟩ := terminate p c hx
      exact ⟨t,_,[],d,overNil _,by simp⟩
    obtain ⟨t,u,v,d,g,rfl⟩ := ih hx
    have b : omitLetter s c a := ⟨ha _ List.mem_cons_self,eq⟩
    exact ⟨t,u,v++[a],d,(overAppend ..).mpr ⟨g,by simp [b]⟩,List.append_assoc ..⟩

def Pull (p : List A → M) (s : A → Prop) (c : A) (L : Lang M) : Lang A :=
  fun x => ∃ t, Decode p s c t x ∧ L t

theorem domain [Finite A] (p : List A → M) (sc : s c) :
    Expr (fun w => ∃ t, Decode p s c t w) := by
  apply (Expr.eps.union ((overExpr s).cat (Expr.atom c))).congr
  intro w
  constructor
  · rintro (rfl|⟨x,_,ok,rfl,rfl⟩)
    · exact ⟨[],.nil⟩
    · exact terminate p c ok
  · rintro ⟨t,d⟩
    rcases d.ending with e|⟨v,rfl⟩
    · exact .inl e
    · exact .inr ⟨v,[c],((overAppend ..).mp (d.good sc)).1,rfl,rfl⟩

theorem pull [Finite A] (sc : s c)
    (b : ∀ a, Expr (fun x => over (omitLetter s c) x ∧ p x = a))
    {L : Lang M} (e : Expr L) : Expr (Pull p s c L) := by
  induction e with
  | empty => exact Expr.empty.congr (by simp [Pull])
  | eps =>
    apply Expr.eps.congr
    intro w
    constructor
    · rintro rfl; exact ⟨[],.nil,rfl⟩
    · rintro ⟨_,d,rfl⟩; cases d; rfl
  | atom a =>
    apply ((b a).cat (Expr.atom c)).congr
    intro w
    constructor
    · rintro ⟨x,_,⟨ok,rfl⟩,rfl,rfl⟩
      exact ⟨_,.cons ok .nil,rfl⟩
    · rintro ⟨_,d,rfl⟩
      cases d with
      | cons ok rest =>
        cases rest
        exact ⟨_,_,⟨ok,rfl⟩,rfl,rfl⟩
  | union _ _ i j =>
    apply (i.union j).congr
    intro w
    constructor
    · rintro (⟨t,d,e⟩|⟨t,d,e⟩)
      · exact ⟨t,d,.inl e⟩
      · exact ⟨t,d,.inr e⟩
    · rintro ⟨t,d,(a|a)⟩
      · exact .inl ⟨t,d,a⟩
      · exact .inr ⟨t,d,a⟩
  | compl _ i =>
    apply ((domain p sc).inter i.compl).congr
    intro w
    constructor
    · rintro ⟨⟨t,d⟩,n⟩
      exact ⟨t,d,fun a => n ⟨t,d,a⟩⟩
    · rintro ⟨t,d,n⟩
      refine ⟨⟨t,d⟩,?_⟩
      rintro ⟨u,f,a⟩
      exact n ((f.unique d rfl) ▸ a)
  | cat _ _ i j =>
    apply (i.cat j).congr
    intro w
    constructor
    · rintro ⟨u,v,⟨x,d,l⟩,⟨y,f,r⟩,rfl⟩
      exact ⟨x++y,d.append f,⟨x,y,l,r,rfl⟩⟩
    · rintro ⟨_,d,x,y,l,r,rfl⟩
      obtain ⟨a,z,rfl,f,g⟩ := d.split
      exact ⟨a,z,⟨x,f,l⟩,⟨y,g,r⟩,rfl⟩

def Compatible (p : List A → M) : Prop :=
  ∀ u v x y, p u = p v → p x = p y → p (u++x) = p (v++y)

def Aperiodic (p : List A → M) : Prop :=
  ∀ u, ∃ n : ℕ, p (List.replicate n u).flatten = p (List.replicate (n+1) u).flatten

/-- An arbitrary representative for each attained value; unattained
letters of the auxiliary alphabet can be expanded as the empty word. -/
def rep (p : List A → M) (m : M) : List A := by
  classical
  exact if h : ∃ w, p w = m then Classical.choose h else []

theorem repEq (p : List A → M) (x : List A) : p (rep p (p x)) = p x := by
  have e : ∃ w, p w = p x := ⟨_,rfl⟩
  rw [rep,dite_eq_left e]
  exact Classical.choose_spec e

def expand (p : List A → M) (c : A) (t : List M) :=
  t.flatMap (fun m => rep p m ++ [c])

theorem expandTail (p : List A → M) (c : A) (t : List M) :
    ∃ w, c::expand p c t = w++[c] := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨[],rfl⟩
  | append_singleton t m _ =>
    exact ⟨c::(expand p c t ++ rep p m),by simp [expand]⟩

theorem Decode.value (d : Decode p s c t x) (h : Compatible p) : p (expand p c t) = p x := by
  induction d with
  | nil => rfl
  | @cons a v t ok _ ih =>
    simp only [expand,List.flatMap_cons,List.append_assoc,List.singleton_append]
    exact h _ _ _ _ (repEq _ _) (h [c] [c] _ _ rfl ih)

def localMap (p : List A → M) (c : A) (t : List M) := p (c::expand p c t)

theorem localCompatible (h : Compatible p) (c : A) : Compatible (localMap p c) := by
  intro u v x y a b
  unfold localMap at *
  simp only [expand,List.flatMap_append]
  change p ((c::expand p c u)++expand p c x) = p ((c::expand p c v)++expand p c y)
  apply (h _ (c::expand p c v) (expand p c x) _ a rfl).trans
  obtain ⟨w,e⟩ := expandTail p c v
  rw [e,List.append_assoc,List.append_assoc]
  exact h w w (c::expand p c x) (c::expand p c y) rfl b

theorem expandPower (p : List A → M) (c : A) (t : List M) (n : ℕ) :
    expand p c (List.replicate n t).flatten = (List.replicate n (expand p c t)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,← ih]
    simp [expand]

theorem localAperiodic (h : Compatible p) (ap : Aperiodic p) (c : A) :
    Aperiodic (localMap p c) := by
  intro t
  obtain ⟨n,hp⟩ := ap (expand p c t)
  refine ⟨n,?_⟩
  unfold localMap
  rw [expandPower,expandPower]
  exact h [c] [c] _ _ rfl hp

theorem smaller (h : Compatible p) (ap : Aperiodic p) (nc : p [c] ≠ p []) (w : List A) :
    p (c::w) ≠ p [] := by
  intro back
  obtain ⟨n,e⟩ := ap [c]
  have next (k : ℕ) : (List.replicate (k+1) [c]).flatten =
      (List.replicate k [c]).flatten ++ [c] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      calc
        _ = [c] ++ (List.replicate (k+1) [c]).flatten := by
          rw [List.replicate_succ,List.flatten_cons]
        _ = ([c] ++ (List.replicate k [c]).flatten) ++ [c] := by
          exact (congrArg ([c] ++ ·) ih).trans (List.append_assoc _ _ _).symm
        _ = _ := by rw [List.replicate_succ,List.flatten_cons]
  have reset (k : ℕ) : p ((List.replicate (k+1) [c]).flatten ++ w) =
      p (List.replicate k [c]).flatten := by
    rw [next,List.append_assoc]
    exact (h _ (List.replicate k [c]).flatten (c::w) [] rfl back).trans (by simp)
  induction n with
  | zero => exact nc e.symm
  | succ n ih =>
    apply ih
    exact (reset n).symm.trans ((h _ _ w w e rfl).trans (reset (n+1)))

theorem combineFibres [Finite A] [Finite M] (h : Compatible p) (sc : s c)
    (b : ∀ i, Expr (fun x => over (omitLetter s c) x ∧ p x = i))
    (mid : ∀ j, Expr (fun t => localMap p c t = j)) (m : M) :
    Expr (fun w => over s w ∧ p w = m) := by
  let L (i : M) := fun x => over (omitLetter s c) x ∧ p x = i
  let R (j : M) := Pull p s c (fun t => localMap p c t = j)
  let fit (i j k : M) := p (rep p i ++ (rep p j ++ rep p k)) = m
  let F (i j k : M) := fun w =>
    fit i j k ∧ LT.cat (L i) (LT.cat (fun x => x = [c]) (LT.cat (R j) (L k))) w
  have all (i j k : M) : Expr (F i j k) :=
    (constant (fit i j k)).inter ((b i).cat ((Expr.atom c).cat
      ((pull sc b (mid j)).cat (b k))))
  have union : Expr (fun w => ∃ i j k, F i j k w) :=
    indexed _ (fun i => indexed _ (fun j => indexed _ (all i j)))
  have same (x z y : List A) (t : List M) (d : Decode p s c t z) :
      p (rep p (p x) ++ (rep p (localMap p c t) ++ rep p (p y))) =
        p (x ++ c::(z++y)) := by
    have middle : p (rep p (localMap p c t)) = p (c::z) :=
      (repEq p _).trans (h [c] [c] _ _ rfl (d.value h))
    exact h _ _ _ _ (repEq p x) (h _ (c::z) _ _ middle (repEq p y))
  apply ((b m).union union).congr
  intro w
  constructor
  · rintro (⟨ok,e⟩|⟨i,j,k,eq,x,_,⟨hx,rfl⟩,⟨_,_,rfl,⟨z,y,⟨t,d,rfl⟩,⟨hy,rfl⟩,rfl⟩,rfl⟩,rfl⟩)
    · exact ⟨fun a g => (ok a g).1,e⟩
    · refine ⟨?_,(same x z y t d).symm.trans eq⟩
      change over s (x++c::(z++y))
      exact (overAppend ..).mpr ⟨fun a g => (hx a g).1,(overCons ..).mpr
        ⟨sc,(overAppend ..).mpr ⟨d.good sc,fun a g => (hy a g).1⟩⟩⟩
  · rintro ⟨hw,e⟩
    rcases firstCut c hw with a|⟨x,b',hx,hb,rfl⟩
    · exact .inl ⟨a,e⟩
    obtain ⟨t,z,y,d,hy,rfl⟩ := lastCut p c hb
    right
    exact ⟨p x,localMap p c t,p y,(same x z y t d).trans e,
      x,c::(z++y),⟨hx,rfl⟩,⟨[c],z++y,rfl,⟨z,y,⟨t,d,rfl⟩,⟨hy,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def members [Finite A] (s : A → Prop) : Finset A := by
  classical
  let _ := Fintype.ofFinite A
  exact Finset.univ.filter s

theorem mem [Finite A] {x : A} : x ∈ members s ↔ s x := by
  classical
  simp [members]

theorem diminishes [Finite A] (sc : s c) :
    (members (omitLetter s c)).card < (members s).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun a h => mem.mpr (mem.mp h).1)).mpr
  exact ⟨c,mem.mpr sc,fun q => (mem.mp q).2 rfl⟩

def image [Finite M] (p : List A → M) : Finset M := members (fun m => ∃ x, p x = m)

theorem shrinks [Finite M] (h : Compatible p) (ap : Aperiodic p) (nc : p [c] ≠ p []) :
    (image (localMap p c)).card < (image p).card := by
  apply Finset.card_lt_card
  have sub : image (localMap p c) ⊆ image p := by
    intro i hi
    obtain ⟨t,e⟩ := mem.mp hi
    exact mem.mpr ⟨_,show p (c::expand p c t) = i from e⟩
  apply (Finset.ssubset_iff_of_subset sub).mpr
  refine ⟨p [],mem.mpr ⟨[],rfl⟩,?_⟩
  intro k
  obtain ⟨t,e⟩ := mem.mp k
  exact smaller h ap nc (expand p c t) e

theorem trivialFibres [Finite A] (h : Compatible p) (unit : ∀ a, s a → p [a] = p []) (m : M) :
    Expr (fun w => over s w ∧ p w = m) := by
  have eq (x : List A) (g : over s x) : p x = p [] := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      obtain ⟨sa,sx⟩ := (overCons ..).mp g
      exact h [a] [] x [] (unit a sa) (ih sx)
  apply ((overExpr s).inter (constant (p [] = m))).congr
  intro w
  exact ⟨fun ⟨u,v⟩ => ⟨u,(eq w u).trans v⟩,fun ⟨u,v⟩ => ⟨u,(eq w u).symm.trans v⟩⟩

/-- The small-alphabet recursion omits a nonidentity letter. The
smaller-image recursion treats the alphabet of block values. -/
theorem bySize {M : Type} [Finite M] (n : ℕ) :
    ∀ {A : Type} [Finite A] (p : List A → M), (image p).card = n →
      Compatible p → Aperiodic p → ∀ s m, Expr (fun w => over s w ∧ p w = m) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n large =>
    intro A fA p dim h ap s
    generalize enum : (members s).card = k
    induction k using Nat.strong_induction_on generalizing s with
    | ind k small =>
      intro m
      by_cases unit : ∀ a, s a → p [a] = p []
      · exact trivialFibres h unit m
      push Not at unit
      obtain ⟨c,sc,nc⟩ := unit
      refine combineFibres h sc (small _ ((diminishes sc).trans_eq enum) _ rfl) ?_ m
      intro i
      have e := large _ ((shrinks h ap nc).trans_eq dim) (localMap p c) rfl
        (localCompatible h c) (localAperiodic h ap c) (fun _ => True) i
      simpa [over] using e

/-- The aperiodic-to-star-free direction, directly on word functions.
The only algebraic requirements are congruence and stability of powers. -/
theorem fibres [Finite A] [Finite M] (p : List A → M)
    (join : ∀ u v x y, p u = p v → p x = p y → p (u++x) = p (v++y))
    (ap : ∀ u, ∃ n : ℕ, p (List.replicate n u).flatten = p (List.replicate (n+1) u).flatten)
    (m : M) : Expr (fun w => p w = m) := by
  simpa [over] using bySize _ p rfl join ap (fun _ => True) m

/-- This includes every subset of the target, even when the word map
is not surjective. -/
theorem inverse [Finite A] [Finite M] (p : List A → M)
    (h : Compatible p) (ap : Aperiodic p) (f : M → Prop) :
    Expr (fun w => f (p w)) := by
  have e (m : M) : Expr (fun w => p w = m ∧ f m) :=
    (fibres p h ap m).inter (constant (f m))
  exact (indexed _ e).congr (by intro w; simp)

/-- In monoid notation, each fibre of any morphism into a finite
aperiodic monoid is star-free over a finite alphabet. -/
theorem monoidFibres [Finite A] [Finite M] [Monoid M]
    (p : List A → M) (unit : p [] = 1) (mul : ∀ u v, p (u ++ v) = p u * p v)
    (ap : ∀ m : M, ∃ n : ℕ, m ^ n = m ^ (n + 1)) (m : M) :
    Expr (fun w => p w = m) := by
  refine fibres p ?_ ?_ m
  · intro u v x y uv xy
    rw [mul, mul, uv, xy]
  · intro u
    have power (n : ℕ) : p (List.replicate n u).flatten = p u ^ n := by
      induction n with
      | zero => simpa using unit
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, mul, ih, pow_succ']
    obtain ⟨n,e⟩ := ap (p u)
    exact ⟨n, (power n).trans (e.trans (power (n+1)).symm)⟩

open LT.Lower LT.Input
variable {Q : Type}

/-- Both the support fibres and their polynomial closure are star-free.
Only the support homomorphism needs to be aperiodic. -/
theorem ofPoly [Finite A] [Finite Q] {P : Table A Q} {qs : List Q} {d : ℝ}
    (sys : System P qs d) (ap : Aperiodic (supp P)) {L : Lang A}
    (pol : Poly.Pol P L) : Expr L := by
  classical
  induction pol with
  | base f =>
    refine inverse (supp P) ?_ ap f
    intro u v x y uv xy
    rw [Poly.suppCat sys, Poly.suppCat sys, uv, xy]
  | union _ _ i j => exact i.union j
  | mark _ a _ i j =>
    apply (i.cat ((Expr.atom a).cat j)).congr
    intro w
    constructor
    · rintro ⟨x,_,l,⟨_,y,rfl,r,rfl⟩,rfl⟩
      exact ⟨x,y,l,r,rfl⟩
    · rintro ⟨x,y,l,r,rfl⟩
      exact ⟨x,a::y,l,⟨[a],y,rfl,r,rfl⟩,rfl⟩

variable [Fintype A] [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- Positive-gap separation with a star-free language in the polynomial
closure of the support fibres. The upper cut is inclusive. -/
theorem separator (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (safe : Sem.RealLeaktight (table P)) (ap : Aperiodic (supp (table P)))
    (accept : Q → Prop) (i : Q) (x y : ℝ) (hy : 0 < y) :
    ∃ L, Expr L ∧ Poly.Pol (table P) L ∧ Recognized L ∧
      (∀ w, x+y ≤ mean (table P w i) (indicator accept).val (states Q) → L w) ∧
      (∀ w, L w → x < mean (table P w i) (indicator accept).val (states Q)) := by
  obtain ⟨_,⟨sys⟩⟩ := supplies P sto
  obtain ⟨L, pol, reg, upper, lower⟩ := Poly.separator P sto safe accept i x y hy
  exact ⟨L, ofPoly sys ap pol, pol, reg, upper, lower⟩

end
end LT.SF
namespace LT.ShortCover
open Real
noncomputable section

private theorem control (h : ℕ) (k d : ℝ) (pk : 0 < k) (pd : 0 < d) :
    (h:ℝ)*log (2*k) ≤ (h:ℝ)*d*k + h*(2/d) := by
  have aux := log_le_self (mul_nonneg pd.le pk.le)
  have key : log (2*k) = log (2/d) + log (d*k) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [key]
  linarith only [mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α:=ℝ) h),
    mul_le_mul_of_nonneg_left (log_le_self (by positivity : 0 ≤ 2/d)) (Nat.cast_nonneg (α:=ℝ) h)]

private theorem small (h : ℕ) (ρ d : ℝ) (pr : 0 < ρ) (pd : 0 < d)
    (bal : log ρ = -((h:ℝ)+1)*d) (ε : ℝ) (ep : 0 < ε)
    (k : ℕ) (pk : 2 ≤ k) (large : log (1/ε)+4+h*(2/d) < (k:ℝ)*d) :
    4*ρ^k*(2*(k:ℝ))^h < ε := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (log_lt_log_iff (by positivity) ep).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,bal]
  rw [log_div one_ne_zero ep.ne',log_one] at large
  linarith only [large,control h k d kp pd,log_le_self (by norm_num : (0:ℝ) ≤ 4)]

theorem cutoff (h : ℕ) (ρ : ℝ) (nn : 0 ≤ ρ) (lt : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ K : ℕ, 2 ≤ K ∧
      (K:ℝ) ≤ C*(1+log (1/ε)) ∧
      4*ρ^K*((2*(K:ℝ))^h - 1)/(2*(K:ℝ)-1) < ε ∧
      (((2*K)^h:ℕ):ℝ) ≤ (2*C)^h*(1+log (1/ε))^h := by
  let r := (1+ρ)/2
  have pr : 0 < r := by unfold r; linarith
  have lr : r < 1 := by unfold r; linarith
  let d := -log r / ((h:ℝ)+1)
  have pd : 0 < d := div_pos (neg_pos.mpr (log_neg pr lr)) (by positivity)
  have bal : log r = -((h:ℝ)+1)*d := by
    unfold d
    field_simp
  let a := (4+(h:ℝ)*(2/d))/d
  let C := a + 1/d + 3
  have ap : 0 < a := by unfold a; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro ε ep e1
  let s := log (1/ε)
  have sp : 0 ≤ s := log_nonneg ((le_div_iff₀ ep).mpr (by simpa))
  let K := ⌈a+s/d⌉₊ + 2
  have k2 : 2 ≤ K := by unfold K; omega
  have lo : a+s/d < (K:ℝ) := by
    unfold K
    push_cast
    linarith [Nat.le_ceil (a+s/d)]
  have hi : (K:ℝ) ≤ C*(1+s) := by
    unfold K C
    push_cast
    have e := Nat.ceil_lt_add_one (by positivity : 0 ≤ a+s/d)
    rw [one_div]
    rw [div_eq_mul_inv] at e ⊢
    linarith only [e,mul_nonneg ap.le sp,sp,inv_pos.mpr pd]
  have big : s + 4 + h*(2/d) < (K:ℝ)*d := by
    have e := mul_lt_mul_of_pos_right lo pd
    unfold a at e
    rw [add_mul,div_mul_cancel₀ _ pd.ne',div_mul_cancel₀ _ pd.ne'] at e
    linarith only [e]
  refine ⟨K,k2,hi,?_,?_⟩
  · have err := small h r d pr pd bal ε ep K k2 big
    have base : 2 ≤ (K:ℝ) := by exact_mod_cast k2
    apply (div_lt_iff₀ (by linarith : 0 < 2*(K:ℝ)-1)).mpr
    apply lt_of_le_of_lt _ (err.trans_le (le_mul_of_one_le_right ep.le (by linarith)))
    have pp := pow_le_pow_left₀ nn (by unfold r; linarith : ρ ≤ r) K
    calc
      _ ≤ 4*ρ^K*(2*(K:ℝ))^h := mul_le_mul_of_nonneg_left
        (sub_le_self _ zero_le_one) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left pp (by norm_num)) (by positivity)
  · push_cast
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    change 2*(K:ℝ) ≤ 2*C*(1+s)
    linarith only [hi]

end
end LT.ShortCover

namespace LT.ShortWitness
open LT.Lower LT.Graph LT.Poly
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ} {U V : Lang A}
  {x y : List A} {l e : Rel Q} {n m : ℕ} {E : Distance A}

/-- Exactly the realizable idempotents, including the identity. -/
abbrev Token (p : Table A Q) := {e : Rel Q // Idempotent e ∧ ∃ w, supp p w = e}

def unitT (s : System p qs d) : Token p :=
  ⟨supp p [], by
    have h := suppCat s [] []
    intro i j
    exact Iff.of_eq (congrFun (congrFun h i) j), [], rfl⟩

def J (p : Table A Q) : Lang A := fun w => supp p w = supp p []
def gap (z : Token p) : Lang A := fun w => J p w ∨ supp p w = z.val

def read : List (Token p × A) → Lang A
  | [] => J p
  | (z,a) :: xs => marked (gap z) a (read xs)

def Pattern (p : Table A Q) (n : ℕ) (U : Lang A) : Prop :=
  ∃ cs : List (Token p × A), cs.length ≤ n ∧
    (cs = [] ∨ ∃ z a t, cs = (z,a)::t ∧ z.val = supp p []) ∧ U = read cs

theorem exactEq : Exact p x e ↔ supp p x = e := by
  constructor
  · intro h; exact funext fun i => funext fun j => propext (h i j).symm
  · rintro rfl _ _; rfl

theorem unitEntry (s : System p qs d) (i j : Q) [DecidableEq Q] :
    p [] i j = if i=j then 1 else 0 := by
  let f : Q → ℝ := fun k => if k=j then 1 else 0
  rw [← (Certificate.singletonMean qs s.nodup (p [] i) f j
    (by simp [f]) (by intro k h; simp [f,h])).1 (s.full j), s.unit]

theorem Jmatrix (s : System p qs d) (h : J p x) : p x = p [] := by
  classical
  have zero (i j : Q) (hne : i ≠ j) : p x i j = 0 := by
    have hz : ¬ supp p x i j := by
      rw [show supp p x = supp p [] from h]
      simp [supp,unitEntry s,hne]
    exact le_antisymm (not_lt.mp hz) (s.nn _ _ _)
  funext i j
  rw [unitEntry s]
  split
  · next eq =>
      subst j
      let f : Q → ℝ := fun k => if k=i then 1 else 0
      have e' : ∀ us, mean (p x i) f us = mass (p x i) us := by
        intro us; induction us with
        | nil => rfl
        | cons q us ih =>
          rw [mean, mass, ih]
          by_cases g : q=i
          · simp [f,g]
          · simp [zero i q (Ne.symm g)]
      rw [← (Certificate.singletonMean qs s.nodup (p x i) f i
        (by simp [f]) (by intro k h; simp [f,h])).1 (s.full i), e', s.unitMass]
  · exact zero i j ‹_›

theorem polynomial (cs : List (Token p × A)) : Pol p (read cs) := by
  induction cs with
  | nil => exact Pol.base (fun e => e = supp p [])
  | cons za cs ih =>
    obtain ⟨z,a⟩ := za
    exact Pol.mark (Pol.base (fun e => e = supp p [] ∨ e = z.val)) a ih

theorem canonical (cs : List (Token p × A)) :
    read cs (cs.map Prod.snd) ∧ ∀ w, read cs w → List.Sublist (cs.map Prod.snd) w := by
  induction cs with
  | nil => exact ⟨rfl,fun _ _ => List.nil_sublist _⟩
  | cons za cs ih =>
    obtain ⟨z,a⟩ := za
    refine ⟨⟨[],_,Or.inl rfl,ih.1,rfl⟩,?_⟩
    rintro _ ⟨u,v,_,hv,rfl⟩
    exact ((ih.2 v hv).cons_cons a).trans (List.sublist_append_right _ _)

theorem catA (U V W : Lang A) : cat (cat U V) W = cat U (cat V W) := by
  funext w; apply propext; constructor
  · rintro ⟨_,c,⟨a,b,ha,hb,rfl⟩,hc,rfl⟩
    exact ⟨a,_,ha,⟨b,c,hb,hc,rfl⟩,List.append_assoc ..⟩
  · rintro ⟨a,_,ha,⟨b,c,hb,hc,rfl⟩,rfl⟩
    exact ⟨_,c,⟨a,b,ha,hb,rfl⟩,hc,(List.append_assoc ..).symm⟩

theorem catMark (U : Lang A) (a : A) (V W : Lang A) :
    cat (marked U a V) W = marked U a (cat V W) := by
  funext w; apply propext; constructor
  · rintro ⟨_,c,⟨x,b,hx,hb,rfl⟩,hc,rfl⟩
    exact ⟨x,_,hx,⟨b,c,hb,hc,rfl⟩,List.append_assoc ..⟩
  · rintro ⟨x,_,hx,⟨b,c,hb,hc,rfl⟩,rfl⟩
    exact ⟨_,c,⟨x,b,hx,hb,rfl⟩,hc,(List.append_assoc x (a::b) c).symm⟩

theorem markCat (U V : Lang A) (a : A) (W : Lang A) :
    cat U (marked V a W) = marked (cat U V) a W := by
  funext w; apply propext; constructor
  · rintro ⟨x,_,hx,⟨b,c,hb,hc,rfl⟩,rfl⟩
    exact ⟨_,c,⟨x,b,hx,hb,rfl⟩,hc,(List.append_assoc ..).symm⟩
  · rintro ⟨_,c,⟨x,b,hx,hb,rfl⟩,hc,rfl⟩
    exact ⟨x,_,hx,⟨b,c,hb,hc,rfl⟩,List.append_assoc ..⟩

theorem unitGap {z : Token p} (h : z.val = supp p []) : gap z = J p := by
  funext w; simp [gap,h,J]

theorem absorb (s : System p qs d) (z : Token p) :
    cat (J p) (gap z) = gap z ∧ cat (gap z) (J p) = gap z := by
  constructor
  · funext w; apply propext; constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      have eq := appendEq s (Jmatrix s hu) (show p v = p v from rfl)
      simp only [List.nil_append] at eq
      have su : supp p (u++v) = supp p v := by unfold supp; rw [eq]
      simpa only [gap,J,su] using hv
    · exact fun h => ⟨[],_,rfl,h,rfl⟩
  · funext w; apply propext; constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      have eq := appendEq s (show p u = p u from rfl) (Jmatrix s hv)
      simp only [List.append_nil] at eq
      have su : supp p (u++v) = supp p u := by unfold supp; rw [eq]
      simpa only [gap,J,su] using hu
    · exact fun h => ⟨_,[],h,rfl,(List.append_nil _).symm⟩

theorem tailJ (s : System p qs d) (cs : List (Token p × A)) :
    cat (read cs) (J p) = read cs := by
  induction cs with
  | nil =>
    have h := (absorb s (unitT s)).2
    rw [unitGap (z:=unitT s) rfl] at h
    exact h
  | cons za cs ih =>
    obtain ⟨z,a⟩ := za
    rw [read,catMark,ih]

theorem insert (s : System p qs d) (cs : List (Token p × A))
    (z : Token p) (a : A) (t : List (Token p × A)) :
    cat (read cs) (cat (gap z) (marked (J p) a (read t))) =
      read (cs ++ (z,a)::t) := by
  induction cs with
  | nil =>
    rw [read,← catA,(absorb s z).1,markCat,(absorb s z).2]
    rfl
  | cons za cs ih =>
    obtain ⟨u,b⟩ := za
    rw [read,catMark,ih,List.cons_append,read]

theorem appendPattern (s : System p qs d) (hu : Pattern p n U) (hv : Pattern p m V) :
    Pattern p (n+m) (cat U V) := by
  obtain ⟨cs,hc,nc,rfl⟩ := hu
  obtain ⟨ts,ht,nt,rfl⟩ := hv
  rcases nt with rfl|⟨z,a,t,rfl,hz⟩
  · rw [show read (p:=p) [] = J p from rfl,tailJ s]
    exact ⟨cs,by omega,nc,rfl⟩
  · refine ⟨cs ++ (z,a)::t,by simp only [List.length_append]; omega,?_,?_⟩
    · rcases nc with rfl|⟨u,b,w,rfl,hw⟩
      · exact Or.inr ⟨z,a,t,rfl,hz⟩
      · exact Or.inr ⟨u,b,_,rfl,hw⟩
    · have h := insert s cs z a t
      rw [unitGap hz,← catA,tailJ s] at h
      rw [read,unitGap hz]; exact h

theorem insertPattern (s : System p qs d) (hu : Pattern p n U) (hv : Pattern p m V)
    (z : Token p) (u : ∀ w, U w → Exact p w z.val) (v : ∀ w, V w → Exact p w z.val) :
    Pattern p (n+m) (cat U (cat (gap z) V)) := by
  by_cases eq : z.val = supp p []
  · obtain ⟨ts,ht,nt,rfl⟩ := hu
    rw [unitGap eq,← catA,tailJ s]
    exact appendPattern s ⟨ts,ht,nt,rfl⟩ hv
  obtain ⟨cs,hc,nc,rfl⟩ := hu
  obtain ⟨ts,ht,nt,rfl⟩ := hv
  rcases nt with rfl|⟨b,a,t,rfl,hb⟩
  · exact False.elim (eq (exactEq.mp (v [] rfl)).symm)
  rcases nc with rfl|⟨c,i,r,rfl,hi⟩
  · exact False.elim (eq (exactEq.mp (u [] rfl)).symm)
  refine ⟨(c,i)::r ++ (z,a)::t, by simp only [List.length_append,List.length_cons] at ht hc ⊢; omega,
    Or.inr ⟨c,i,_,rfl,hi⟩,?_⟩
  rw [show read ((b,a)::t) = marked (gap b) a (read t) from rfl,unitGap hb]
  exact insert s _ _ _ _

def Qual (p : Table A Q) (d : ℝ) (h : ℕ) (l e : Rel Q) : Lang A :=
  fun w => Exact p w e ∧ ∀ i j, l i j → floorAt d h ≤ p w i j

def Many (n : ℕ) (L : Lang A) : Lang A := fun w =>
  ∃ xs : List (List A), xs.length=n ∧ (∀ z ∈ xs, L z) ∧ w=xs.flatten

def Rho (d : ℝ) (H : ℕ) : ℝ := 1 - min (1/2) (floorAt d H)

def B (K : ℕ) (ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | h+1 => 2 * (K:ℝ) * B K ρ h + 4*ρ^K

def Small (p : Table A Q) (E : Distance A) (n : ℕ) (t : ℝ)
    (L : Lang A) (w : List A) : Prop :=
  ∃ U, Pattern p n U ∧ U w ∧ (∀ v, U v → L v) ∧ ∀ a b, U a → U b → E.dist a b ≤ t

theorem manySmall (s : System p qs d) {L : Lang A} {t : ℝ}
    (xs : List (List A)) (ne : xs ≠ []) (sm : ∀ w ∈ xs, Small p E n t L w) :
    Small p E (xs.length * n) ((xs.length:ℝ)*t) (Many xs.length L) xs.flatten := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨u,pu,ux,uL,du⟩ := sm x (by simp)
    by_cases eq : xs = []
    · subst xs
      simp only [List.length_cons,List.length_nil,Nat.zero_add,one_mul,Nat.cast_one,
        List.flatten_cons,List.flatten_nil,List.append_nil]
      exact ⟨u,pu,ux,fun w hw => ⟨[w],rfl,by simpa using uL w hw,by simp⟩,du⟩
    obtain ⟨v,pv,vx,vL,dv⟩ := ih eq (fun w hw => sm w (by simp [hw]))
    rw [List.length_cons,Nat.add_mul,one_mul,Nat.add_comm (xs.length*n)]
    refine ⟨cat u v,appendPattern s pu pv,⟨_,_,ux,vx,rfl⟩,?_,?_⟩
    · rintro _ ⟨a,b,ha,hb,rfl⟩
      obtain ⟨ts,ht,allT,rfl⟩ := vL b hb
      exact ⟨a::ts,by simp [ht],List.forall_mem_cons.mpr ⟨uL a ha,allT⟩,rfl⟩
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,z,hc,hz,rfl⟩
      refine le_trans (E.append ..) ?_
      push_cast
      linarith only [du a c ha hc,dv b z hb hz]

theorem three (s : System p qs d) {h : ℕ} {m : List A}
    (g : Good l e) (ie : Idempotent e) (a : Qual p d h l e x) (b : Qual p d h l e y)
    (em : Exact p m e) :
    Qual p d (h+1) (Sharp l) e (x ++ (m ++ y)) := by
  let law := s.toLaw
  refine ⟨exactTwice law ie a.1 (exactTwice law ie em b.1), ?_⟩
  intro i t hit
  have last : floorAt d h ≤ p (m ++ y) t t := by
    apply wholeRow law
    intro q hq
    exact b.2 q t (sharpReturn g qs law.full hit ((em t q).mpr hq))
  rw [squareStep]
  exact le_trans (productFloor (bounds law.pos law.small h).1 (a.2 i t hit.1) last)
    (onePath law x (m ++ y) i t t)

theorem flattenExact (s : System p qs d) {h : ℕ}
    (ie : Idempotent e) (hn : 1 ≤ n) (a : Many n (Qual p d h l e) x) : Exact p x e := by
  obtain ⟨xs,hx,allX,rfl⟩ := a
  exact exactMany s.toLaw ie xs (by intro eq; simp [eq] at hx; omega)
    (fun i hi => (allX i hi).1)

theorem ends {L : Lang A} (hn : 1 ≤ n) (a : Many n L x) :
    (∃ b m, L b ∧ Many (n-1) L m ∧ x = b ++ m) ∧
    (∃ m b, Many (n-1) L m ∧ L b ∧ x = m ++ b) := by
  obtain ⟨xs,hx,allX,rfl⟩ := a
  constructor
  · cases xs with
    | nil => simp at hx; omega
    | cons b bs =>
      obtain ⟨hb,hs⟩ := List.forall_mem_cons.mp allX
      exact ⟨b,_,hb,⟨bs,by simp at hx; omega,hs,rfl⟩,rfl⟩
  · induction xs using List.reverseRecOn with
    | nil => simp at hx; omega
    | append_singleton bs b _ =>
      exact ⟨_,b,⟨bs,by simp at hx; omega,fun z hz => allX z (by simp [hz]),rfl⟩,
        allX b (by simp),by simp⟩

theorem shortWide (s : System p qs d) {h : ℕ} (g : Good l e) (ie : Idempotent e)
    (hn : 3 ≤ n) (a : Many n (Qual p d h l e) x) :
    Qual p d (h+1) (Sharp l) e x := by
  obtain ⟨b,m,hb,hm,rfl⟩ := (ends (by omega) a).1
  obtain ⟨z,c,hz,hc,rfl⟩ := (ends (by omega) hm).2
  exact three s g ie hb hc (flattenExact s ie (by omega) hz)

theorem longWide (s : System p qs d) {h : ℕ} (g : Good l e) (ie : Idempotent e)
    (hn : 2 ≤ n) (a : Many n (Qual p d h l e) x) (b : Many n (Qual p d h l e) y)
    {m : List A} (hm : J p m ∨ supp p m = e) :
    Qual p d (h+1) (Sharp l) e (x ++ (m ++ y)) := by
  obtain ⟨i,u,hi,hu,rfl⟩ := (ends (by omega) a).1
  obtain ⟨v,j,hv,hj,rfl⟩ := (ends (by omega) b).2
  have eu := flattenExact s ie (by omega) hu
  have ev := flattenExact s ie (by omega) hv
  have em : Exact p (m++v) e := by
    rcases hm with hm|hm
    · apply exactEq.mpr
      rw [suppCat s,show supp p m = supp p [] from hm,← suppCat s,List.nil_append]
      exact exactEq.mp ev
    · exact exactTwice s.toLaw ie (exactEq.mpr hm) ev
  simpa only [List.append_assoc] using three s g ie hi hj (exactTwice s.toLaw ie eu em)


def RowL1 (p : Table A Q) (qs : List Q) (x y : List A) (i : Q) :=
  mass (fun j => |p x i j - p y i j|) qs

theorem posNeg (a b : Q → ℝ) (qs : List Q) :
    ∃ u v : Test Q, mass (fun j => |a j - b j|) qs =
      (mean a u.val qs - mean b u.val qs) + (mean b v.val qs - mean a v.val qs) := by
  let u : Test Q := ⟨fun j => if b j ≤ a j then 1 else 0,by intro j; by_cases h : b j ≤ a j <;> simp [h]⟩
  let v : Test Q := ⟨fun j => if b j ≤ a j then 0 else 1,by intro j; by_cases h : b j ≤ a j <;> simp [h]⟩
  refine ⟨u,v,?_⟩
  induction qs with
  | nil => simp [mass,mean]
  | cons j qs ih =>
    rw [mass,ih,mean,mean,mean,mean]
    by_cases hj : b j ≤ a j
    · simp only [u,v,ite_eq_left hj,mul_one,mul_zero,abs_of_nonneg (sub_nonneg.mpr hj)]
      ring
    · simp only [u,v,ite_eq_right hj,mul_one,mul_zero,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hj))]
      ring

structure Control (p : Table A Q) (qs : List Q) (d : ℝ) (H : ℕ) (E : Distance A) : Prop where
  congr : ∀ x y, p x = p y → E.dist x y ≤ 0
  rows : ∀ x y i, RowL1 p qs x y i ≤ E.dist x y + E.dist y x
  shrink : ∀ {l e : Rel Q} {h k : ℕ} {x y u v : List A},
    h ≤ H → Good l e → Idempotent e →
    Many k (Qual p d h l e) x → Many k (Qual p d h l e) y →
    (J p u ∨ supp p u = e) → (J p v ∨ supp p v = e) →
    E.dist (x ++ (u ++ y)) (x ++ (v ++ y)) ≤ 2 * Rho d H ^ k

theorem stronger {D F : Type} {Z : Blocks A D} {T : Action A D F Q} {r : ℝ}
    (laws : LocalLaws Z E T r) (span : ∀ f g i j, T.val f i - T.val g j ≤ 1)
    (z : D) (ls rs : List (List A)) (left : ∀ x ∈ ls, Z.good z x)
    (right : ∀ x ∈ rs, Z.good z x) (u v : List A) (hu : Z.gap z u) (hv : Z.gap z v) :
    E.dist (ls.flatten ++ (u ++ rs.flatten)) (ls.flatten ++ (v ++ rs.flatten))
      ≤ r ^ rs.length + r ^ ls.length := by
  have sf (xs : List (List A)) (good : ∀ x ∈ xs, Z.good z x) (f : F) :
      Osc T z (T.act xs.flatten f) (r ^ xs.length) := by
    induction xs with
    | nil =>
      rw [List.flatten_nil,List.length_nil,T.nilAct,pow_zero]
      exact fun i j _ => span f f i j
    | cons x xs ih =>
      obtain ⟨gx,gs⟩ := List.forall_mem_cons.mp good
      rw [List.flatten_cons,T.catAct,List.length_cons,pow_succ']
      exact laws.mix z x gx _ _ (pow_nonneg laws.nn _) (ih gs)
  have pf (xs : List (List A)) (good : ∀ x ∈ xs, Z.good z x) (f g : F) (b : ℝ)
      (hb : 0 ≤ b) (closed : ClosedBound T z f g b) :
      ClosedBound T z (T.act xs.flatten f) (T.act xs.flatten g) b ∧
      Everywhere T (T.act xs.flatten f) (T.act xs.flatten g) (b + r ^ xs.length) := by
    induction xs with
    | nil =>
      rw [List.flatten_nil,List.length_nil,T.nilAct,T.nilAct,pow_zero]
      exact ⟨closed,fun i => le_trans (span f g i i) (le_add_of_nonneg_left hb)⟩
    | cons x xs ih =>
      obtain ⟨gx,gs⟩ := List.forall_mem_cons.mp good
      obtain ⟨hc,ha⟩ := ih gs
      rw [List.flatten_cons,T.catAct,T.catAct,List.length_cons,pow_succ']
      exact ⟨laws.stay z x gx _ _ b hc, laws.lose z x gx _ _ b _ (pow_nonneg laws.nn _) hc ha⟩
  apply laws.dual
  intro f
  rw [T.catAct,T.catAct,T.catAct,T.catAct]
  have hg := laws.gap z u v hu hv _ _ (sf rs right f)
  exact (pf ls left _ _ _ (pow_nonneg laws.nn _) hg).2


theorem control (s : System p qs d) (H : ℕ) : ∃ E, Control p qs d H E := by
  classical
  let law := s.toLaw
  let δ : ℝ := min (1/2) (floorAt d H)
  have pos : 0 < δ := lt_min (by norm_num) (bounds law.pos law.small H).1
  have cap : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  obtain ⟨Z,good,slot⟩ := makeBlocks law s.alphabet s.finiteAlphabet H
  let same := fun (z : Tag Q) (i j : Q) => Recurrent z.val.2 i ∧ z.val.2 i j
  obtain ⟨E,T,valEq,relEq,evalRow,dual⟩ := makeModel law s.start s.unit same
  let C : Certificate Z E T δ := {
    qs := qs
    full := law.full
    low := fun z => z.val.1
    high := fun z => z.val.2
    graph := fun z => z.property.1
    shape := by intro z i j; rw [relEq]
    pos := pos
    cap := cap
    p := p
    nn := law.nn
    unitMass := law.unitMass
    evalRow := evalRow
    dual := dual
    lower := fun z x ok i j hij => le_trans (min_le_right _ _) (((good z x).mp ok).2 i j hij)
    middle := slot
    next := by
      intro w a i j
      have ez (v : List A) : Exact p v (supp p v) := fun _ _ => Iff.rfl
      exact (exactProd law (ez w) (ez [a]) i j).symm
  }
  have readBound (x y : List A) (i : Q) (f : Test Q) :
      mean (p x i) f.val qs - mean (p y i) f.val qs ≤ E.dist x y := by
    have h := (dual x y _).mp le_rfl f i
    rw [evalRow,evalRow,valEq] at h
    exact h
  refine ⟨E,?_,?_,?_⟩
  · intro x y eq
    apply (dual x y _).mpr
    intro f i
    rw [evalRow,evalRow,eq,sub_self]
  · intro x y i
    obtain ⟨u,v,e⟩ := posNeg (p x i) (p y i) qs
    rw [RowL1,e]
    exact add_le_add (readBound x y i u) (readBound y x i v)
  · intro l e h k x y u v hh g ie hx hy hu hv
    obtain ⟨ls,hl,gl,rfl⟩ := hx
    obtain ⟨rs,hr,gr,rfl⟩ := hy
    let z : Tag Q := ⟨(l,e),g,ie⟩
    have mem (w : List A) (q : Qual p d h l e w) : Z.good z w :=
      (good z w).mpr ⟨q.1,fun i j ij =>
        le_trans (floorAnti s.pos s.small h H hh) (q.2 i j ij)⟩
    have gp (w : List A) (a : J p w ∨ supp p w = e) : Z.gap z w := by
      apply (slot z w).mpr
      rcases a with a|a
      · right; intro i j
        change supp p w i j ↔ i=j
        rw [show supp p w = supp p [] from a]
        by_cases eq : i=j <;> simp [supp,unitEntry s,eq]
      · exact Or.inl (fun i j => (exactEq.mpr a i j).symm)
    have span (f g : Test Q) (i j : Q) : T.val f i - T.val g j ≤ 1 := by
      rw [valEq]
      exact le_trans (sub_le_self _ (g.property j).1) (f.property i).2
    have a := stronger C.localOfRows span z ls rs (fun w hw => mem w (gl w hw))
      (fun w hw => mem w (gr w hw)) u v (gp u hu) (gp v hv)
    rw [hl,hr,← two_mul] at a
    exact a

end LT.ShortWitness

namespace LT.ShortWitness
open LT.Lower LT.Graph LT.Poly
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ} {U V : Lang A}
  {x y : List A} {l e : Rel Q} {n m : ℕ} {E : Distance A}

variable {h H K : ℕ}

theorem rhoBounds (s : System p qs d) (H : ℕ) :
    0 ≤ Rho d H ∧ Rho d H < 1 := by
  have a : 0 < min (1/2) (floorAt d H) :=
    lt_min (by norm_num) (bounds s.pos s.small H).1
  have b : min (1/2) (floorAt d H) ≤ 1/2 := min_le_left _ _
  unfold Rho
  constructor <;> linarith

theorem Bnonneg {r : ℝ} (hr : 0 ≤ r) (K h : ℕ) : 0 ≤ B K r h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => rw [B]; positivity

theorem Bclosed (k : 2 ≤ K) (r : ℝ) (h : ℕ) :
    B K r h = 4*r^K*((2*(K:ℝ))^h - 1)/(2*(K:ℝ)-1) := by
  have a : 2 ≤ (K:ℝ) := by exact_mod_cast k
  have b : 2*(K:ℝ)-1 ≠ 0 := by linarith
  induction h with
  | zero => simp [B]
  | succ h ih =>
    rw [B,ih,pow_succ]
    field_simp
    ring

theorem stepError {r : ℝ} (hr : 0 ≤ r) (le : n ≤ 2*K) :
    (n:ℝ) * (B K r h / 2) ≤ B K r (h+1) / 2 := by
  have nc : (n:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast le
  rw [B]
  linarith only [mul_le_mul_of_nonneg_right nc (Bnonneg hr K h),pow_nonneg hr K]

/-- Dual test error is half the desired row bound. -/
def Local (p : Table A Q) (d : ℝ) (E : Distance A) (H K h : ℕ)
    (l e : Rel Q) (w : List A) : Prop :=
  Small p E ((2*K)^h) (B K (Rho d H) h / 2) (Qual p d h l e) w

theorem localWide (s : System p qs d) (c : Control p qs d H E)
    (k : 2 ≤ K) (hh : h ≤ H) (g : Good l e) (ie : Idempotent e)
    (xs : List (List A)) (len : 3 ≤ xs.length)
    (allX : ∀ x ∈ xs, Local p d E H K h l e x) :
    Local p d E H K (h+1) (Sharp l) e xs.flatten := by
  by_cases few : xs.length < 2*K
  · obtain ⟨U,⟨cs,hc,nc,eq⟩,hx,hq,du⟩ := manySmall s xs
      (by intro he; simp [he] at len) allX
    refine ⟨U,⟨cs,?_,nc,eq⟩,hx,fun y hy => shortWide s g ie len (hq y hy),?_⟩
    · rw [pow_succ']
      exact le_trans hc (Nat.mul_le_mul_right _ few.le)
    · exact fun a b ha hb => le_trans (du a b ha hb)
        (stepError (rhoBounds s H).1 few.le)
  obtain ⟨ls,ms,rs,rfl,hl,hr⟩ :
      ∃ ls ms rs, xs = ls ++ (ms ++ rs) ∧ ls.length = K ∧ rs.length = K := by
    refine ⟨xs.take K, (xs.drop K).take (xs.length - 2*K),
      (xs.drop K).drop (xs.length - 2*K), ?_, ?_, ?_⟩
    · rw [List.take_append_drop, List.take_append_drop]
    · rw [List.length_take]; omega
    · rw [List.length_drop, List.length_drop]; omega
  obtain ⟨kl,kmr⟩ := List.forall_mem_append.mp allX
  obtain ⟨km,kr⟩ := List.forall_mem_append.mp kmr
  have left := manySmall s ls (by intro he; simp [he] at hl; omega) kl
  have right := manySmall s rs (by intro he; simp [he] at hr; omega) kr
  rw [hl] at left
  rw [hr] at right
  obtain ⟨u,pu,ux,qu,du⟩ := left
  obtain ⟨v,pv,vy,qv,dv⟩ := right
  have eu := fun w hw => flattenExact s ie (by omega) (qu w hw)
  have ev := fun w hw => flattenExact s ie (by omega) (qv w hw)
  let z : Token p := ⟨e,ie,_,exactEq.mp (eu _ ux)⟩
  have goodGap : gap z ms.flatten := by
    by_cases em : ms = []
    · subst ms; exact Or.inl rfl
    right; apply exactEq.mp
    apply exactMany s.toLaw ie ms em
    intro w hw
    obtain ⟨_,_,hit,qa,_⟩ := km w hw
    exact (qa w hit).1
  rw [List.flatten_append,List.flatten_append]
  have pl := insertPattern s pu pv z eu ev
  rw [← two_mul,← mul_assoc,← pow_succ'] at pl
  refine ⟨_,pl,⟨_,_,ux,⟨_,_,goodGap,vy,rfl⟩,rfl⟩,?_,?_⟩
  · rintro _ ⟨a,_,ha,⟨m,b,hm,hb,rfl⟩,rfl⟩
    exact longWide s g ie k (qu a ha) (qv b hb) hm
  · rintro _ _ ⟨a,_,ha,⟨m,b,hm,hb,rfl⟩,rfl⟩ ⟨a',_,ha',⟨m',b',hm',hb',rfl⟩,rfl⟩
    have mid := c.shrink hh g ie (qu a ha) (qv b hb) (u:=m) (v:=m') hm hm'
    have tail := E.append m' b m' b'
    rw [E.self] at tail
    refine le_trans (E.triangle _ (a ++ (m' ++ b)) _) ?_
    rw [B]
    linarith only [mid, E.append a (m' ++ b) a' (m' ++ b'), tail, du a a' ha ha', dv b b' hb hb']

theorem localTree (s : System p qs d) (c : Control p qs d H E)
    (k : 2 ≤ K) (tr : Lower.Tree p h x l e) (hh : h ≤ H) :
    Local p d E H K h l e x := by
  induction tr with
  | leaf h w short =>
    have repr : ∃ cs : List (Token p × A), Pattern p ((2*K)^h) (read cs) ∧
        read cs w ∧ ∀ v, read cs v → p v = p w := by
      cases w with
      | nil =>
        exact ⟨[],⟨[],by simp,Or.inl rfl,rfl⟩,rfl,fun _ hv => Jmatrix s hv⟩
      | cons a w =>
        have we : w = [] := List.length_eq_zero_iff.mp (by simpa using short)
        subst w
        let z := unitT s
        have hp : 1 ≤ (2*K)^h := Nat.one_le_pow _ _ (by omega)
        refine ⟨[(z,a)],⟨[(z,a)],hp,Or.inr ⟨z,a,[],rfl,rfl⟩,rfl⟩,
          ⟨[],[],Or.inl rfl,rfl,rfl⟩,?_⟩
        rintro _ ⟨u,v,hu,hv,rfl⟩
        rw [unitGap (z:=z) rfl] at hu
        exact appendEq s (Jmatrix s hu) (appendEq s (show p [a] = p [a] from rfl) (Jmatrix s hv))
    obtain ⟨cs,pc,hit,eq⟩ := repr
    refine ⟨_,pc,hit,?_,?_⟩
    · intro v hv
      have eqv := eq v hv
      refine ⟨exactEq.mpr (by unfold supp; rw [eqv]),?_⟩
      intro i j ij
      rw [eqv]
      exact le_trans (bounds s.pos s.small h).2 (s.leaf w short i j ij)
    · intro a b ha hb
      exact le_trans (c.congr _ _ ((eq a ha).trans (eq b hb).symm))
        (div_nonneg (Bnonneg (rhoBounds s H).1 K h) (by norm_num))
  | @binary h x y l e r f _ _ ix iy =>
    obtain ⟨u,pu,hx,qu,du⟩ := ix (by omega)
    obtain ⟨v,pv,hy,qv,dv⟩ := iy (by omega)
    obtain ⟨cs,hc,nc,eq⟩ := appendPattern s pu pv
    refine ⟨_,⟨cs,?_,nc,eq⟩,⟨_,_,hx,hy,rfl⟩,?_,?_⟩
    · rw [pow_succ']
      rw [← two_mul] at hc
      exact le_trans hc (Nat.mul_le_mul_right _ (by omega))
    · rintro _ ⟨a,b,ha,hb,rfl⟩
      obtain ⟨ea,pa⟩ := qu a ha
      obtain ⟨eb,pb⟩ := qv b hb
      refine ⟨exactProd s.toLaw ea eb, ?_⟩
      rintro i j ⟨z,iz,zj⟩
      rw [squareStep]
      exact le_trans (productFloor (bounds s.pos s.small h).1 (pa i z iz) (pb z j zj))
        (onePath s.toLaw a b i z j)
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨a',b',ha',hb',rfl⟩
      have bound := stepError (h:=h) (K:=K) (n:=2) (rhoBounds s H).1 (by omega)
      push_cast at bound
      linarith only [E.append a b a' b',du a a' ha ha',dv b b' hb hb',bound]
  | @wide h x y mid l e g _ ie _ _ ne _ ix iy im =>
    have ht : h ≤ H := by omega
    have n : 3 ≤ (x :: (mid ++ [y])).length := by
      have hp : mid.length ≠ 0 := fun hz => ne (List.length_eq_zero_iff.mp hz)
      rw [List.length_cons,List.length_append,List.length_singleton]
      omega
    have a : ∀ w ∈ x :: (mid ++ [y]), Local p d E H K h l e w :=
      List.forall_mem_cons.mpr ⟨ix ht,List.forall_mem_append.mpr
        ⟨fun v hv => im v hv ht,fun v hv => (List.mem_singleton.mp hv).symm ▸ iy ht⟩⟩
    simpa only [List.flatten_cons,List.flatten_append,List.flatten_nil,List.append_nil]
      using localWide s c k ht g ie _ n a

end LT.ShortWitness

namespace LT.ShortWitness
open LT.Lower LT.Graph LT.Poly
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ} {U V : Lang A}
  {x y : List A} {l e : Rel Q} {n m : ℕ} {E : Distance A}

variable {h H K : ℕ}

def Sound (p : Table A Q) (qs : List Q) (t : ℝ) (U : Lang A) : Prop :=
  ∀ x y, U x → U y → supp p x = supp p y ∧ ∀ i, RowL1 p qs x y i ≤ t

theorem treePattern (s : System p qs d) (k : 2 ≤ K) (tr : Lower.Tree p h x l e)
    (hh : h ≤ H) :
    ∃ U, Pattern p ((2*K)^h) U ∧ U x ∧ (∀ v, U v → Qual p d h l e v) ∧
      Sound p qs (B K (Rho d H) h) U := by
  obtain ⟨E,c⟩ := control s H
  obtain ⟨U,pu,hx,qu,du⟩ := localTree s c k tr hh
  refine ⟨U,pu,hx,qu,?_⟩
  intro a b ha hb
  refine ⟨(exactEq.mp (qu a ha).1).trans (exactEq.mp (qu b hb).1).symm,?_⟩
  intro i
  linarith only [c.rows a b i,du a b ha hb,du b a hb ha]

theorem treeWitness (s : System p qs d) (k : 2 ≤ K) (tr : Lower.Tree p h x l e)
    (hh : h ≤ H) :
    ∃ r : List A, r.Sublist x ∧ r.length ≤ (2*K)^h ∧ supp p r = supp p x ∧
      Qual p d h l e r ∧ ∀ i, RowL1 p qs x r i ≤ B K (Rho d H) h := by
  obtain ⟨_,⟨cs,len,_,rfl⟩,hx,qu,du⟩ := treePattern s k tr hh
  obtain ⟨hit,sub⟩ := canonical cs
  obtain ⟨eq,row⟩ := du _ _ hx hit
  exact ⟨_,sub x hx,by simpa using len,eq.symm,qu _ hit,row⟩

theorem patternWitness (pu : Pattern p n U) :
    Pol p U ∧ ∃ r, U r ∧ r.length ≤ n ∧ ∀ w, U w → r.Sublist w := by
  obtain ⟨cs,len,_,rfl⟩ := pu
  obtain ⟨hit,sub⟩ := canonical cs
  exact ⟨polynomial cs,_,hit,by simpa using len,sub⟩

/-- The m+1 term counts the initial letter, m further letters, and m
realizable idempotents. No free choice of an initial or terminal gap. -/
def Count (p : Table A Q) (D : ℕ) : ℕ :=
  1 + ∑ m ∈ Finset.range D, Nat.card A ^ (m+1) * Nat.card (Token p) ^ m

theorem listsOf (X : Type) [Fintype X] (n : ℕ) :
    ∃ L : List (List X), L.length = Nat.card X ^ n ∧ ∀ x : List X, x.length = n → x ∈ L := by
  induction n with
  | zero =>
    refine ⟨[[]],by simp,?_⟩
    intro x hx; simp [List.length_eq_zero_iff.mp hx]
  | succ n ih =>
    obtain ⟨L,len,full⟩ := ih
    refine ⟨((Finset.univ : Finset X).toList ×ˢ L).map (fun t => t.1::t.2),?_,?_⟩
    · rw [List.length_map,List.length_product,Finset.length_toList,Finset.card_univ,
        len,Nat.card_eq_fintype_card,pow_succ']
    · rintro (_|⟨a,x⟩) hx
      · simp at hx
      · exact List.mem_map.mpr ⟨(a,x),List.mem_product.mpr
          ⟨by simp,full x (by simpa using hx)⟩,rfl⟩

theorem countPatterns (s : System p qs d) (D : ℕ) :
    ∃ L : List (Lang A), L.length = Count p D ∧ ∀ U, Pattern p D U → U ∈ L := by
  classical
  let := Fintype.ofList qs s.full
  let := Fintype.ofList s.alphabet s.finiteAlphabet
  let : Fintype (Token p) := by unfold Token; infer_instance
  induction D with
  | zero =>
    refine ⟨[J p],by simp [Count],?_⟩
    rintro _ ⟨cs,len,_,rfl⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
    exact List.mem_singleton.mpr rfl
  | succ D ih =>
    obtain ⟨L,len,full⟩ := ih
    obtain ⟨T,tlen,tfull⟩ := listsOf (Token p × A) D
    let words := ((Finset.univ : Finset A).toList ×ˢ T).map
      (fun t => read ((unitT s,t.1)::t.2))
    refine ⟨L ++ words,?_,?_⟩
    · unfold words
      rw [List.length_append,List.length_map,List.length_product,tlen,len,Count,Count,
        Finset.sum_range_succ,Finset.length_toList,Finset.card_univ]
      simp only [Nat.card_eq_fintype_card,Fintype.card_prod,mul_pow,pow_succ]
      ring
    · rintro U ⟨cs,le,norm,rfl⟩
      apply List.mem_append.mpr
      by_cases h : cs.length ≤ D
      · exact Or.inl (full _ ⟨cs,h,norm,rfl⟩)
      right
      rcases norm with rfl|⟨z,a,t,rfl,hz⟩
      · simp at h
      have eq : z = unitT s := Subtype.ext hz
      subst z
      have ht : t.length = D := by simp only [List.length_cons] at h le; omega
      exact List.mem_map.mpr ⟨(a,t),List.mem_product.mpr ⟨by simp,tfull t ht⟩,rfl⟩

def Cover (p : Table A Q) (qs : List Q) (D : ℕ) (t : ℝ) : Prop :=
  ∃ L : List (Lang A), L.length ≤ Count p D ∧
    (∀ U ∈ L, Pattern p D U ∧ Sound p qs t U ∧ Pol p U ∧ Recognized U ∧
      ∃ r, U r ∧ r.length ≤ D ∧ ∀ w, U w → r.Sublist w ∧ supp p r = supp p w ∧
        ∀ i, RowL1 p qs w r i ≤ t) ∧
    ∀ w, ∃ U ∈ L, U w

theorem allCover (s : System p qs d) (forest : ∀ w, ∃ l e, Lower.Tree p H w l e)
    (k : 2 ≤ K) {t : ℝ} (err : B K (Rho d H) H ≤ t) :
    Cover p qs ((2*K)^H) t := by
  classical
  obtain ⟨F,len,allF⟩ := countPatterns s ((2*K)^H)
  let ok := fun U => Pattern p ((2*K)^H) U ∧ Sound p qs t U
  refine ⟨F.filter (fun U => decide (ok U)),le_trans (List.length_filter_le ..) len.le,?_,?_⟩
  · intro U hu
    obtain ⟨pu,du⟩ : ok U := of_decide_eq_true (List.mem_filter.mp hu).2
    obtain ⟨pol,r,hit,le,sub⟩ := patternWitness pu
    refine ⟨pu,du,pol,regular s pol,r,hit,le,?_⟩
    intro w hw
    obtain ⟨eq,row⟩ := du _ _ hw hit
    exact ⟨sub w hw,eq.symm,row⟩
  · intro w
    obtain ⟨l,e,tw⟩ := forest w
    obtain ⟨U,pu,hw,_,du⟩ := treePattern s k tw le_rfl
    refine ⟨U,List.mem_filter.mpr ⟨allF U pu,decide_eq_true ?_⟩,hw⟩
    refine ⟨pu,?_⟩
    intro a b ha hb
    obtain ⟨eq,row⟩ := du _ _ ha hb
    exact ⟨eq,fun i => le_trans (row i) err⟩
end LT.ShortWitness

namespace LT.ShortWitness
open LT.Lower LT.Graph LT.Poly
variable {A Q : Type} {p : Table A Q} {qs : List Q} {d : ℝ} {U V : Lang A}
  {x y : List A} {l e : Rel Q} {n m : ℕ} {E : Distance A}

open Real

/-- One choice of K, uniformly for all words, with a quantified
length bound and a finite cover by support-fibre marked products. -/
theorem polylogCover (s : System p qs d) (forest : Forest p) :
    ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K : ℕ, 2 ≤ K ∧ (K:ℝ) ≤ C*(1+log (1/ε)) ∧
      B K (Rho d H) H < ε ∧
      (((2*K)^H:ℕ):ℝ) ≤ (2*C)^H*(1+log (1/ε))^H ∧
      Cover p qs ((2*K)^H) (B K (Rho d H) H) := by
  obtain ⟨H,f⟩ := forest
  obtain ⟨nn,lt⟩ := rhoBounds s H
  obtain ⟨C,pos,bound⟩ := ShortCover.cutoff H (Rho d H) nn lt
  refine ⟨H,C,pos,?_⟩
  intro ε ep e1
  obtain ⟨K,k,kc,err,len⟩ := bound ε ep e1
  exact ⟨K,k,kc,by rw [Bclosed k]; exact err,len,allCover s f k le_rfl⟩

theorem leaktightCover (s : System p qs d) (safe : Sem.RealLeaktight p) :
    ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K : ℕ, 2 ≤ K ∧ (K:ℝ) ≤ C*(1+log (1/ε)) ∧
      B K (Rho d H) H < ε ∧
      (((2*K)^H:ℕ):ℝ) ≤ (2*C)^H*(1+log (1/ε))^H ∧
      Cover p qs ((2*K)^H) (B K (Rho d H) H) :=
  polylogCover s (certify s (factorizeSystem s)
    (Sem.toAlgebraic s (Sem.semantic_iff_real.mpr safe)))

theorem leaktightWitness (s : System p qs d) (safe : Sem.RealLeaktight p) :
    ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ w, ∃ r : List A, r.Sublist w ∧
        (r.length:ℝ) ≤ C * (1+log (1/ε))^H ∧ supp p r = supp p w ∧
        ∀ i, RowL1 p qs w r i < ε := by
  obtain ⟨H,C,c,h⟩ := leaktightCover s safe
  refine ⟨H,(2*C)^H,by positivity,?_⟩
  intro ε ep e1 w
  obtain ⟨K,_,_,err,len,F,_,allF,hit⟩ := h ε ep e1
  obtain ⟨U,hu,hw⟩ := hit w
  obtain ⟨_,_,_,_,r,_,le,good⟩ := allF U hu
  obtain ⟨sub,eq,row⟩ := good w hw
  exact ⟨r,sub,le_trans (Nat.cast_le.mpr le) len,eq,fun i => lt_of_le_of_lt (row i) err⟩

end LT.ShortWitness


/-! ### A single approximating machine with star-free state languages -/
namespace LT.SF
noncomputable section
open LT.Input LT.Lower
variable {A I Q : Type}

/-- Right quotient by one letter, including a possible empty right factor. -/
theorem Expr.rightLetter {L : Lang A} (e : Expr L) (a : A) :
    Expr (fun w => L (w ++ [a])) := by
  induction e with
  | empty => exact .empty
  | eps => exact Expr.empty.congr (by simp)
  | atom b =>
    apply (Expr.eps.inter (constant (a = b))).congr
    intro w
    cases w <;> simp
  | union _ _ x y => exact x.union y
  | compl _ x => exact x.compl
  | @cat U V f _ i j =>
    apply ((f.cat j).union (i.inter (constant (V [])))).congr
    intro w
    constructor
    · rintro (⟨u,v,h,k,rfl⟩|⟨h,k⟩)
      · exact ⟨u,v++[a],h,k,List.append_assoc ..⟩
      · exact ⟨w++[a],[],h,k,(List.append_nil _).symm⟩
    · rintro ⟨u,v,h,k,eq⟩
      cases v using List.reverseRecOn with
      | nil =>
        rw [List.append_nil] at eq
        exact .inr ⟨eq.symm ▸ h,k⟩
      | append_singleton v b =>
        rw [← List.append_assoc] at eq
        have ee := congrArg List.reverse eq
        simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
          List.cons.injEq] at ee
        obtain ⟨rfl,_⟩ := ee
        exact .inl ⟨u,v,h,k,List.append_cancel_right eq⟩

theorem Expr.rightWord {L : Lang A} (e : Expr L) (u : List A) :
    Expr (fun w => L (w ++ u)) := by
  induction u using List.reverseRecOn generalizing L with
  | nil => simpa using e
  | append_singleton u a ih =>
    simpa only [List.append_assoc] using ih (e.rightLetter a)

theorem allTests [Finite I] (f : I → Lang A) (e : ∀ i, Expr (f i)) :
    Expr (fun w => ∀ i, f i w) := by
  apply (indexed (fun i w => ¬f i w) (fun i => (e i).compl)).compl.congr
  intro w
  simp

/-- A finite simultaneous residual automaton. For each pair of different
residuals one distinguishing suffix and one test suffice. -/
theorem residual [Fintype I] (L : I → Lang A) (sf : ∀ i, Expr (L i))
    (reg : ∀ i, Recognized (L i)) :
    ∃ M : Machine A, (∀ q, Expr (fun w => M.run w = q)) ∧
      ∀ u v, M.run u = M.run v → ∀ i, L i u ↔ L i v := by
  classical
  let C := (Finset.univ : Finset I).toList.map L
  have ok : ∀ U ∈ C, Recognized U := by
    intro U h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact reg i
  obtain ⟨N,hn⟩ := finiteProduct C ok
  obtain ⟨r,hr⟩ := representatives N
  let code := fun (w x : List A) (i : I) => L i (w ++ x)
  let S := Set.range code
  let s : List A → S := Set.rangeFactorization code
  have same (u v : List A) (eq : N.run u = N.run v) : s u = s v := by
    apply Subtype.ext
    funext x i
    apply propext
    have ex : N.run (u ++ x) = N.run (v ++ x) := by
      simp only [Machine.run,List.foldl_append] at eq ⊢
      rw [eq]
    exact hn _ _ ex (L i) (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  let _ : Fintype N.Q := Fintype.ofList N.states N.full
  have onto : Function.Surjective (fun q : N.Q => s (r q)) := by
    rintro ⟨_,w,rfl⟩
    exact ⟨N.run w,same _ _ (hr w)⟩
  let _ : Fintype S := Fintype.ofSurjective _ onto
  let step (q : S) (a : A) : S := ⟨fun x i => q.val (a::x) i,by
    obtain ⟨w,hw⟩ := q.property
    refine ⟨w++[a],?_⟩
    rw [← hw]
    funext x i
    simp [code]⟩
  let M : Machine A := ⟨S,Finset.univ.toList,by simp,s [],step⟩
  have run (w : List A) : M.run w = s w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      change (w++[a]).foldl M.step M.init = _
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      change step (M.run w) a = _
      rw [ih]
      apply Subtype.ext
      funext x i
      change L i (w ++ a::x) = L i ((w++[a])++x)
      simp
  refine ⟨M,?_,?_⟩
  · intro q
    change S at q
    have cut (t : S) : ∃ U : Lang A, Expr U ∧ (∀ w, s w = q → U w) ∧
        (∀ w, U w → s w = t → t = q) := by
      by_cases eq : t = q
      · exact ⟨_,anyWord,fun _ _ => trivial,fun _ _ _ => eq⟩
      have diff : ∃ x i, ¬(t.val x i ↔ q.val x i) := by
        by_contra! no
        exact eq (Subtype.ext (funext fun x => funext fun i => propext (no x i)))
      obtain ⟨x,i,ne⟩ := diff
      have test : Expr (fun w => (s w).val x i) := (sf i).rightWord x
      by_cases yes : q.val x i
      · refine ⟨_,test,fun w e => by rw [e]; exact yes,?_⟩
        intro w hw wt
        rw [wt] at hw
        exact (ne ⟨fun _ => yes, fun _ => hw⟩).elim
      · refine ⟨_,test.compl,fun w e => by rw [e]; exact yes,?_⟩
        intro w hw wt
        rw [wt] at hw
        exact (ne ⟨fun h => (hw h).elim, fun h => (yes h).elim⟩).elim
    choose U e inQ outQ using cut
    apply (allTests U e).congr
    intro w
    rw [run]
    exact ⟨fun h => outQ (s w) w (h _) rfl,fun h t => inQ t w h⟩
  · intro u v eq i
    rw [run,run] at eq
    have t := congrArg (fun q : S => q.val [] i) eq
    change L i (u++[]) = L i (v++[]) at t
    simpa only [List.append_nil] using Iff.of_eq t

variable [Fintype A] [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- One DFA, with each internal state fibre star-free. The output at a state
is itself the stochastic matrix of a representative word. -/
theorem matrix (P : A → Matrix Q Q ℝ) (sto : Stochastic P)
    (safe : Sem.RealLeaktight (table P)) (ap : Aperiodic (supp (table P)))
    (ε : ℝ) (pos : 0 < ε) :
    ∃ M : Machine A, ∃ r : M.Q → List A,
      (∀ q, Expr (fun w => M.run w = q)) ∧
      (∀ w, M.run (r (M.run w)) = M.run w) ∧
      ∀ w i j, |table P w i j - table P (r (M.run w)) i j| < ε := by
  classical
  obtain ⟨_,⟨sys⟩⟩ := supplies P sto
  let h := ε / 2
  have hp : 0 < h := half_pos pos
  let I := Q × Q × Fin (⌊1/h⌋₊ + 2)
  let level (z : I) : ℝ := z.2.2.val * h
  have test (z : I) : ∃ L : Lang A, Expr L ∧ Recognized L ∧
      (∀ w, level z + h ≤ table P w z.1 z.2.1 → L w) ∧
      (∀ w, L w → level z < table P w z.1 z.2.1) := by
    obtain ⟨U,e,_,reg,yes,no⟩ := separator P sto safe ap
      (fun k => k = z.2.1) z.1 (level z) h hp
    have eq (w : List A) :
        mean (table P w z.1) (indicator (fun k => k = z.2.1)).val (states Q) =
          table P w z.1 z.2.1 :=
      (Certificate.singletonMean (states Q) sys.nodup (table P w z.1)
        (indicator (fun k => k = z.2.1)).val z.2.1 (by simp [indicator])
        (by intro k ne; simp [indicator,ne])).1 (sys.full _)
    simp only [eq] at yes no
    exact ⟨U,e,reg,yes,no⟩
  choose L sf reg yes no using test
  obtain ⟨M,fib,agree⟩ := residual L sf reg
  obtain ⟨r,hr⟩ := representatives M
  have near (u v : List A) (same : M.run u = M.run v) (i j : Q) :
      table P v i j < table P u i j + ε := by
    let b := table P u i j
    have bn : 0 ≤ b := sys.nn u i j
    have cap : b ≤ 1 := Sem.cap sys u i j
    have small : ⌊b/h⌋₊ ≤ ⌊1/h⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right cap hp.le)
    let z : I := (i,j,⟨⌊b/h⌋₊+1,by omega⟩)
    have val : level z = ((⌊b/h⌋₊ : ℝ) + 1) * h := by
      change ((↑(⌊b/h⌋₊ + 1) : ℝ)) * h = _
      rw [Nat.cast_add,Nat.cast_one]
    have high : b < level z := by
      rw [val]
      exact (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    have low : level z ≤ b + h := by
      rw [val,add_mul,one_mul]
      exact add_le_add_left ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg bn hp.le))) _
    by_contra! bad
    have inV : L z v := yes z v (by
      change level z + h ≤ table P v i j
      change b + ε ≤ table P v i j at bad
      have two : h + h = ε := add_halves _
      linarith only [bad,low,two])
    exact (lt_asymm high) (no z u ((agree u v same z).mpr inV))
  refine ⟨M,r,fib,hr,?_⟩
  intro w i j
  rw [abs_lt]
  constructor <;> linarith only [near _ _ (hr w) i j,near _ _ (hr w).symm i j]

end
end LT.SF
namespace LT.Input
open LT.Lower LT.Sem
variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty Q]
  (P : A → Matrix Q Q ℝ)

theorem simonMatrix (h : Stochastic P) (safe : RealLeaktight (table P)) :
    RealMatrixApprox (table P) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P h
  exact Simon.simpleMatrix s safe

theorem simonCsl (h : Stochastic P) (safe : RealLeaktight (table P))
    (i : Q) (F : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    RealSeparates (fun w => ∑ j, table P w i j * (indicator F).val j) x y := by
  obtain ⟨_,⟨s⟩⟩ := supplies P h
  simpa only [meanSum] using Simon.simpleRegular s safe i F x y hy

theorem shortSubsequence (h : Stochastic P) (safe : RealLeaktight (table P)) :
    ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ w, ∃ r : List A, r.Sublist w ∧
        (r.length : ℝ) ≤ C * (1+Real.log (1/ε))^H ∧
        (∀ i j, 0 < table P r i j ↔ 0 < table P w i j) ∧
        ∀ i, ∑ j, |table P w i j - table P r i j| < ε := by
  obtain ⟨_,⟨s⟩⟩ := supplies P h
  obtain ⟨H,C,hc,t⟩ := ShortWitness.leaktightWitness s safe
  refine ⟨H,C,hc,?_⟩
  intro ε ep e1 w
  obtain ⟨r,sub,b,eq,row⟩ := t ε ep e1 w
  refine ⟨r,sub,b,?_,?_⟩
  · intro i j
    change supp (table P) r i j ↔ supp (table P) w i j
    rw [eq]
  · intro i
    have f (a : Q → ℝ) (xs : List Q) :
        mass a xs = mean a (fun _ => 1) xs := by
      induction xs with
      | nil => rfl
      | cons k xs ih => rw [mass,mean,mul_one,ih]
    simpa only [ShortWitness.RowL1,f,meanSum,mul_one] using row i
end LT.Input



namespace FT

/-- Ordinary factorization of a finite sequence of already constructed blocks.
Packing one or two blocks is shorthand for weakening or binary concatenation. -/
inductive Ordinary {S : Type} (a : Alg S) (h : Nat) : Nat → Word S → Prop where
  | leaf (b : Nat) (z : List S × S) (t : Tree a h z.1 z.2) :
      Ordinary a h b [z]
  | bin {b : Nat} {u v : Word S} :
      Ordinary a h b u → Ordinary a h b v → Ordinary a h (b+1) (u ++ v)
  | pack {b : Nat} {ws : List (Word S)} {e : S}
      (idem : a.mul e e = e) (ne : ws ≠ [])
      (eq : ∀ w, w ∈ ws → val a w = e)
      (all : ∀ w, w ∈ ws → Ordinary a h b w) :
      Ordinary a h (b+1) ws.flatten

variable {S : Type} {a : Alg S} {h b c : Nat} {w : Word S}

theorem Ordinary.lift (tr : Ordinary a h b w) (le : b ≤ c) : Ordinary a h c w := by
  induction tr generalizing c with
  | leaf _ z t => exact .leaf _ z t
  | bin _ _ l r =>
    cases c with
    | zero => omega
    | succ c => exact .bin (l (by omega)) (r (by omega))
  | pack idem ne eq _ ih =>
    cases c with
    | zero => omega
    | succ c => exact .pack idem ne eq (fun w hw => ih w hw (by omega))

theorem Ordinary.ne (tr : Ordinary a h b w) : w ≠ [] := by
  induction tr with
  | leaf => simp
  | bin _ _ l _ => simp [l]
  | @pack _ ws _ _ ne _ _ ih =>
    cases ws with
    | nil => contradiction
    | cons w ws => simp [ih w (by simp)]

end FT
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat} {w : Word S}

namespace Ordinary

/-- A local strict decrease found inside an ordinary factorization. -/
private def Drop (R : Rank a) (t : Nat) (w : Word S) : Prop :=
  ∃ u v z : Word S, ∃ x, w = u ++ (v ++ z) ∧ v ≠ [] ∧
    Tree a t (flat v) x ∧ R.r x < R.r (val a v)

private theorem dropFocus {u v z : Word S} {b t : Nat} (d : Drop R b v)
    (le : b ≤ t) : Drop R t (u ++ (v ++ z)) := by
  obtain ⟨l,m,r,x,he,nm,tm,lo⟩ := d
  exact ⟨u ++ l,m,r ++ z,x,by rw [he]; simp only [List.append_assoc],nm,liftTree tm le,lo⟩

/-- Either all local products survive or a nonempty factor admits
a strict drop, both within the original height budget. -/
private theorem detect (R : Rank a) (tr : Ordinary a h b w) :
    Tree a (h+b) (flat w) (val a w) ∨ Drop R (h+b) w := by
  induction tr with
  | leaf b z t =>
    left
    rw [FinishRank.flatSingle,valOne]
    exact liftTree t (by omega)
  | @bin b u v _ _ l r =>
    rcases l with lt | ld
    · rcases r with rt | rd
      · left
        rw [flatAdd,valAdd]
        exact .bin lt rt
      · right
        simpa using (dropFocus (t:=h+(b+1)) (u:=u) (z:=[]) rd (by omega))
    · right
      simpa using (dropFocus (t:=h+(b+1)) (u:=[]) (z:=v) ld (by omega))
  | @pack b ws e idem ne eq all ih =>
    rcases firstMiss (fun z : Word S => Tree a (h+b) (flat z) e) ws with
      yes | ⟨us,vs,z,rfl,_,bad⟩
    · have ht : ∀ z, z ∈ ws.map flat → Tree a (h+b) z e := by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        exact yes u hu
      have t := FT.pack idem (by simpa using ne) ht
      rw [flatList] at t
      have ev := valList idem ne eq
      rcases t with tx | ⟨diff,tx⟩
      · exact .inl (by rw [ev]; exact tx)
      · right
        have nz := (Ordinary.pack idem ne eq all).ne
        refine ⟨[],ws.flatten,[],_,by simp,nz,tx,?_⟩
        rw [ev]
        exact R.lower e idem diff
    · have hz : z ∈ us ++ z :: vs := by simp
      have d := (ih z hz).resolve_left (by rw [eq z hz]; exact bad)
      right
      rw [List.flatten_append,List.flatten_cons]
      exact dropFocus d (Nat.le_succ _)

private theorem rankLe {v : Word S} (ne : v ≠ []) (g : Good R h k v) :
    R.r (val a v) ≤ k := by
  cases v with
  | nil => contradiction
  | cons z zs =>
    exact Nat.le_trans (R.first z.2 (val a zs)) (g z (by simp)).2

theorem minimum (tr : Ordinary a h b w) (min : ∀ x, k ≤ R.r x) (ok : Good R h k w) :
    Tree a (h + b) (flat w) (val a w) := by
  rcases detect R tr with t | ⟨u,v,z,x,eq,ne,_,lo⟩
  · exact t
  · have vg : Good R h k v := by
      intro p hp
      apply ok p
      rw [eq]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hp)))
    have := rankLe ne vg
    have := min x
    omega

end Ordinary

/-- Convert an ordinary decomposition into a stabilized tree of equal value,
or a nonempty prefix of lower rank. Only a falling prefix costs one extra level. -/
theorem ordinaryWin
    (o : ∀ w, w ≠ [] → Good R h k w → R.r (val a w) = k → Ordinary a h b w)
    (w : Word S) (ne : w ≠ []) (g : Good R h k w) (rk : R.r (val a w) = k) :
    Tree a (h+b) (flat w) (val a w) ∨ Fall R k (h+b+1) w := by
  suffices ∀ (n : Nat) (w : Word S), w.length ≤ n → w ≠ [] → Good R h k w →
      R.r (val a w) = k → Tree a (h+b) (flat w) (val a w) ∨ Fall R k (h+b+1) w from
    this w.length w (Nat.le_refl _) ne g rk
  intro n
  induction n with
  | zero =>
    intro u le nu
    exact False.elim (nu (List.length_eq_zero_iff.mp (by omega)))
  | succ n ih =>
    intro y le ny gy ry
    rcases Ordinary.detect R (o y ny gy ry) with t | ⟨u,v,z,x,eq,nv,tv,lo⟩
    · exact .inl t
    subst y
    right
    have vg : Good R h k v :=
      fun p hp => gy p (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hp))))
    have lv := Nat.lt_of_lt_of_le lo (Ordinary.rankLe nv vg)
    by_cases nu : u = []
    · subst u
      exact ⟨v,z,x,rfl,nv,liftTree tv (Nat.le_succ _),lv⟩
    have gu : Good R h k u := fun p hp => gy p (List.mem_append.mpr (.inl hp))
    have ru : R.r (val a u) = k := by
      have a1 := Ordinary.rankLe nu gu
      have a2 := R.first (val a u) (val a (v ++ z))
      rw [valAdd u] at ry
      omega
    have lu : u.length ≤ n := by
      have incl : v.length ≠ 0 := fun e => nv (List.length_eq_zero_iff.mp e)
      rw [List.length_append,List.length_append] at le
      omega
    rcases ih u lu nu gu ru with tu | fu
    · refine ⟨u ++ v,z,a.mul (val a u) x,(List.append_assoc _ _ _).symm,?_,?_,?_⟩
      · simp [nu]
      · rw [flatAdd]
        exact Tree.bin tu tv
      · exact Nat.lt_of_le_of_lt (R.last _ _) lv
    · exact fallRight fu _

theorem ordinaryEqual
    (o : ∀ w, w ≠ [] → Good R h k w → R.r (val a w) = k → Ordinary a h b w) :
    FinishRank.EqualAt R h k (h+b+1) := by
  intro w ne g rk
  exact (ordinaryWin o w ne g rk).imp (fun t => liftTree t (Nat.le_succ _)) id

end FT
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}
variable {p q c : S × S} {cs : List (S × S)} {w : Word S}

/-- A stack of loops between copies of the same cut costs a single
level for an ordinary factorization. -/
theorem ordinaryLoops {ws : List (Word S)} (ne : ws ≠ [])
    (loops : ∀ z, z ∈ ws → Path (Edge R h k) cs c c z)
    (done : ∀ z, z ∈ ws → Ordinary a b (3*cs.length) z) :
    Ordinary a b (3*cs.length + 1) ws.flatten := by
  cases ws with
  | nil => contradiction
  | cons z zs =>
    have hz := loops z (by simp)
    exact .pack (loopFacts hz hz).1 ne
      (fun x hx => (loopFacts hz (loops x hx)).2.1) done

/-- Restrict only the interior cuts and charge at most three levels per color. -/
theorem pathInternal (t : Path (Edge R h k) cs p q w) :
    Ordinary a h (3*cs.length) w := by
  induction cs generalizing p q w with
  | nil =>
    cases t with
    | one e => exact .leaf _ _ e.1
    | step _ m _ => contradiction
  | cons c cs ih =>
    rw [List.length_cons]
    rcases splitPath t with short|⟨u,v,ws,rfl,hu,hv,loops⟩
    · exact (ih short).lift (by omega)
    have lu := ih hu
    have rv := ih hv
    by_cases emp : ws = []
    · subst ws
      rw [List.flatten_nil,List.nil_append]
      exact (Ordinary.bin lu rv).lift (by omega)
    · have part := ordinaryLoops emp loops (fun z hz => ih (loops z hz))
      have tail := Ordinary.bin part (rv.lift (Nat.le_succ _))
      exact (Ordinary.bin (lu.lift (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))) tail).lift
        (by omega)

private theorem changeColors {ds : List (S × S)}
    (t : Path (Edge R h k) cs p q w) (sub : ∀ x, x ∈ cs → x ∈ ds) :
    Path (Edge R h k) ds p q w := by
  induction t with
  | one e => exact .one e
  | step e m _ ih => exact .step e (sub _ m) ih

/-- Move the start color to the front of the list. The split now has no
leading segment outside the loop stack. -/
theorem splitInitial (t : Path (Edge R h k) cs p q w) (hp : p ∈ cs) :
    ∃ ds : List (S × S), ∃ ws : List (Word S), ∃ v,
      cs.length = ds.length + 1 ∧ w = ws.flatten ++ v ∧
      (∀ z, z ∈ ws → Path (Edge R h k) ds p p z) ∧ Path (Edge R h k) ds p q v := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
  have t' : Path (Edge R h k) (p :: (l ++ r)) p q w := by
    apply changeColors t
    intro x hx
    simp only [List.mem_cons,List.mem_append] at hx ⊢
    exact hx.elim (fun h => Or.inr (Or.inl h))
      (fun h => h.elim Or.inl (fun u => Or.inr (Or.inr u)))
  rcases splitPath t' with short|⟨u,v,ws,rfl,hu,hv,loops⟩
  · exact ⟨_,[],_,by simp [Nat.add_assoc],rfl,by simp,short⟩
  · refine ⟨_,u :: ws,v,by simp [Nat.add_assoc],by simp,?_,hv⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact hu
    · exact loops _ m

/-- Charging the start color for the first stack saves one level. -/
theorem pathOrdinary (t : Path (Edge R h k) cs p q w) (hp : p ∈ cs) :
    Ordinary a h (3*cs.length - 1) w := by
  obtain ⟨ds,ws,v,len,rfl,loops,last⟩ := splitInitial t hp
  have tail := pathInternal last
  by_cases emp : ws = []
  · subst ws
    rw [List.flatten_nil,List.nil_append]
    exact tail.lift (by omega)
  · have top := ordinaryLoops emp loops (fun z hz => pathInternal (loops z hz))
    exact (Ordinary.bin top (tail.lift (Nat.le_succ _))).lift (by omega)

private theorem earlyGood {u v : Word S} {z : List S × S}
    (eq : w ++ [z] = u ++ v) (nv : v ≠ []) (good : Good R h k w) : Good R h k u := by
  induction u generalizing w with
  | nil => intro a m; simp at m
  | cons x xs ih =>
    cases w with
    | nil =>
      have num := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_nil] at num
      have : 0 < v.length := List.length_pos_iff.mpr nv
      omega
    | cons y ys =>
      rw [List.cons_append,List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,tail⟩ := eq
      have rest := ih tail (fun a m => good a (List.mem_cons_of_mem _ m))
      intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact good _ (by simp)
      · exact rest _ m

private theorem pathRestore (t : Path (Edge R b k) cs p q w)
    (g : Good R h k w) : Path (Edge R h k) cs p q w := by
  induction t with
  | one e => exact .one ⟨(g _ (by simp)).1,e.2⟩
  | step e m _ ih =>
    exact .step ⟨(g _ (by simp)).1,e.2⟩ m
      (ih (fun z hz => g z (List.mem_cons_of_mem _ hz)))

end FT
namespace FT
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}
variable {p q c : S × S} {cs : List (S × S)} {w : Word S}

private theorem pathGood (t : Path (Edge R h k) cs p q w) : Good R h k w := by
  induction t with
  | one e =>
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨e.1,e.2.1⟩
  | step e _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact ⟨e.1,e.2.1⟩
    · exact ih _ m

/-- At the minimum rank even the last block may be one level taller:
the final join reserves that level for it. -/
theorem pathMinimum {z : List S × S} (min : ∀ x, k ≤ R.r x)
    (t : Path (Edge R (h+1) k) cs p q (w ++ [z])) (hp : p ∈ cs) (good : Good R h k w) :
    Tree a (h + (3*cs.length-1)) (flat (w++[z])) (val a (w++[z])) := by
  obtain ⟨ds,ws,v,len,eq,loops,last⟩ := splitInitial t hp
  have tail := (pathInternal last).minimum min (pathGood last)
  rw [eq]
  by_cases emp : ws = []
  · subst ws
    rw [List.flatten_nil,List.nil_append]
    exact liftTree tail (by omega)
  · have first := earlyGood eq (pathNe last) good
    have top := ordinaryLoops emp loops (b := h) (fun x hx => pathInternal
      (pathRestore (loops x hx) (fun y hy => first y (List.mem_flatten.mpr ⟨x,hx,hy⟩))))
    have left := top.minimum min first
    have right := liftTree tail (show h+1+3*ds.length ≤ h+(3*ds.length+1) by omega)
    rw [flatAdd,valAdd]
    exact liftTree (Tree.bin left right) (by omega)
end FT
/-! A same-score cut admits a code in the same score layer. -/
namespace FT

variable {S : Type}

private theorem regularAt (a : Alg S) (x y : S)
    (hx : (mkRank a).r (a.mul x y) = (mkRank a).r x)
    (hy : (mkRank a).r (a.mul x y) = (mkRank a).r y) :
    ∃ t, a.mul (a.mul (a.mul x y) t) (a.mul x y) = a.mul x y := by
  obtain ⟨r,hr⟩ := RankWitness.recoverRight a x y hx
  obtain ⟨s,hs⟩ := RankWitness.recoverLeft a x y hy
  exact ⟨a.mul r s, by rw [← a.assoc (a.mul x y) r s,hr,a.assoc,hs]⟩

theorem endsForProduct (a : Alg S) (x y : S)
    (hx : (mkRank a).r (a.mul x y) = (mkRank a).r x)
    (hy : (mkRank a).r (a.mul x y) = (mkRank a).r y) :
    ∃ e f, (mkRank a).r e = (mkRank a).r x ∧ (mkRank a).r f = (mkRank a).r y ∧
      a.mul e e = e ∧ a.mul f f = f ∧ a.mul e x = x ∧ a.mul y f = y := by
  obtain ⟨t,ht⟩ := regularAt a x y hx hy
  obtain ⟨r,hr⟩ := RankWitness.recoverRight a x y hx
  obtain ⟨s,hs⟩ := RankWitness.recoverLeft a x y hy
  let z := a.mul x y
  have l : (mkRank a).r (a.mul z t) = (mkRank a).r z := by
    apply Nat.le_antisymm ((mkRank a).first _ _)
    have h := (mkRank a).first (a.mul z t) z
    change a.mul (a.mul z t) z = z at ht
    rw [ht] at h
    exact h
  have u : (mkRank a).r (a.mul t z) = (mkRank a).r z := by
    apply Nat.le_antisymm ((mkRank a).last _ _)
    have h := (mkRank a).last z (a.mul t z)
    change a.mul (a.mul z t) z = z at ht
    rw [← a.assoc,ht] at h
    exact h
  refine ⟨a.mul z t,a.mul t z,l.trans hx,u.trans hy,?_,?_,?_,?_⟩
  · rw [← a.assoc,ht]
  · rw [a.assoc,← a.assoc z,ht]
  · calc
      _ = a.mul (a.mul z t) (a.mul z r) := congrArg _ hr.symm
      _ = x := by rw [← a.assoc,ht,hr]
  · calc
      _ = a.mul (a.mul s z) (a.mul t z) := congrArg (fun b => a.mul b (a.mul t z)) hs.symm
      _ = y := by rw [a.assoc,← a.assoc z,ht,hs]

private theorem rightIdeal_eq {a : Alg S} {p q : S} (x : S) (hx : a.mul p x = q)
    (y : S) (hy : a.mul q y = p) :
    RankWitness.rightIdeal a p = RankWitness.rightIdeal a q := by
  funext w
  apply propext
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨a.mul y s,by rw [← a.assoc,hy]⟩
  · rintro ⟨s,rfl⟩
    exact ⟨a.mul x s,by rw [← a.assoc,hx]⟩

/-- Fix the product z. Code an interior cut (p,q) by q₀ t p, where z t z = z
and q₀ is a chosen right factor with the same principal right ideal as q.
The code still generates this right ideal, so q₀ can be recovered, then p,
then q. -/
theorem countCuts [Fintype S] (a : Alg S) (k : Nat) (z : S) (hz : (mkRank a).r z = k) :
    ∃ cs : List (S × S),
      cs.length ≤ (Finset.univ.filter (fun x => (mkRank a).r x = k)).card ∧
      ∀ p q, (mkRank a).r p = k → (mkRank a).r q = k → a.mul p q = z → (p,q) ∈ cs := by
  classical
  let P (c : S × S) := (mkRank a).r c.1 = k ∧ (mkRank a).r c.2 = k ∧ a.mul c.1 c.2 = z
  let cuts := Finset.univ.filter P
  have facts {c : S × S} (hc : c ∈ cuts) : P c := (Finset.mem_filter.mp hc).2
  refine ⟨cuts.toList,?_,fun p q hp hq e => Finset.mem_toList.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hq,e⟩)⟩
  rw [Finset.length_toList]
  by_cases has : cuts.Nonempty
  · obtain ⟨d,hd⟩ := has
    obtain ⟨d1,d2,dm⟩ := facts hd
    have de : (mkRank a).r (a.mul d.1 d.2) = k := by rw [dm,hz]
    obtain ⟨t,ht⟩ := regularAt a d.1 d.2 (de.trans d1.symm) (de.trans d2.symm)
    rw [dm] at ht
    let I := RankWitness.rightIdeal a
    let sel (R : S → Prop) (q : S) := I q = R ∧ ∃ p, P (p,q)
    let pick (R : S → Prop) := if h : ∃ q, sel R q then h.choose else a.one
    let rep (c : S × S) := pick (I c.2)
    let code (c : S × S) := a.mul (a.mul (rep c) t) c.1
    have chosen (c : S × S) (hc : c ∈ cuts) : sel (I c.2) (rep c) := by
      have u : ∃ q, sel (I c.2) q := ⟨c.2,rfl,c.1,facts hc⟩
      unfold rep pick
      rw [dite_eq_left u]
      exact u.choose_spec
    have split (c : S × S) (hc : c ∈ cuts) :
        (∃ r, a.mul z r = c.1) ∧ (∃ s, a.mul s z = c.2) := by
      obtain ⟨h1,h2,hm⟩ := facts hc
      have e : (mkRank a).r (a.mul c.1 c.2) = k := by rw [hm,hz]
      rw [← hm]
      exact ⟨RankWitness.recoverRight a _ _ (e.trans h1.symm),
        RankWitness.recoverLeft a _ _ (e.trans h2.symm)⟩
    have back (c : S × S) (hc : c ∈ cuts) : a.mul (code c) c.2 = rep c := by
      obtain ⟨_,p,hp,hq,hm⟩ := chosen c hc
      change (mkRank a).r (rep c) = k at hq
      change a.mul p (rep c) = z at hm
      obtain ⟨s,hs⟩ := RankWitness.recoverLeft a p (rep c) (by rw [hm]; exact hz.trans hq.symm)
      rw [hm] at hs
      unfold code
      rw [a.assoc,(facts hc).2.2,← hs,a.assoc s,a.assoc s,ht]
    have ci (c : S × S) (hc : c ∈ cuts) : I (code c) = I c.2 := by
      have u : I (code c) = I (rep c) :=
        rightIdeal_eq c.2 (back c hc) (a.mul t c.1) (a.assoc _ _ _).symm
      exact u.trans (chosen c hc).1
    apply Finset.card_le_card_of_injOn code
    · intro c hc
      have u := (mkRank a).last (a.mul (rep c) t) c.1
      have v := (mkRank a).first (code c) c.2
      rw [back c hc] at v
      obtain ⟨_,p,_,hq,_⟩ := chosen c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_antisymm
        (u.trans (facts hc).1.le) (hq.ge.trans v)⟩
    · intro c hc b hb he
      have ideals : I c.2 = I b.2 := (ci c hc).symm.trans ((congrArg I he).trans (ci b hb))
      have eqRep : rep c = rep b := congrArg pick ideals
      obtain ⟨_,p,_,_,hp⟩ := chosen c hc
      change a.mul p (rep c) = z at hp
      have recover (j : S × S) (hj : j ∈ cuts) (eq : rep c = rep j) :
          a.mul p (code j) = j.1 := by
        obtain ⟨r,hr⟩ := (split j hj).1
        calc
          _ = a.mul (a.mul z t) j.1 := by unfold code; rw [← eq,← a.assoc,← a.assoc,hp]
          _ = a.mul (a.mul z t) (a.mul z r) := congrArg _ hr.symm
          _ = j.1 := by rw [← a.assoc,ht,hr]
      have same : c.1 = b.1 :=
        (recover c hc rfl).symm.trans ((congrArg (a.mul p) he).trans (recover b hb eqRep))
      have mem : I c.2 b.2 := by rw [ideals]; exact ⟨a.one,a.right _⟩
      obtain ⟨s,hs⟩ := (split c hc).2
      obtain ⟨r,hr⟩ := mem
      have zr : a.mul z r = z := by
        calc
          _ = a.mul (a.mul c.1 c.2) r := congrArg (fun v => a.mul v r) (facts hc).2.2.symm
          _ = z := by rw [a.assoc,hr,same,(facts hb).2.2]
      have same' : c.2 = b.2 := by
        calc
          _ = a.mul s z := hs.symm
          _ = a.mul s (a.mul z r) := congrArg _ zr.symm
          _ = b.2 := by rw [← a.assoc,hs,hr]
      exact Prod.ext same same'
  · rw [Finset.not_nonempty_iff_eq_empty.mp has,Finset.card_empty]
    exact Nat.zero_le _

end FT
namespace FT.Linear
open FinishRank
variable {S : Type} {a : Alg S} {R : Rank a} {h k b : Nat}

def Step (R : Rank a) (h k b : Nat) : Prop :=
  ∀ w : Word S, w ≠ [] → Good R h k w → R.r (val a w) = k →
    Tree a (h+b) (flat w) (val a w) ∨ Fall R k (h+b+1) w

theorem advance (step : Step R h k b) (rest front : Word S)
    (ne : front ≠ []) (rk : R.r (val a front) = k)
    (ok : Good R h k (front ++ rest)) :
    Tree a (h+b) (flat (front ++ rest)) (val a (front ++ rest)) ∨
      Fall R k (h+b+1) (front ++ rest) := by
  induction rest generalizing front with
  | nil =>
    rw [List.append_nil] at ok ⊢
    exact step front ne ok rk
  | cons z zs ih =>
    have eq : front ++ (z :: zs) = (front ++ [z]) ++ zs := by simp
    have ne' : front ++ [z] ≠ [] := by simp
    by_cases r : R.r (val a (front ++ [z])) = k
    · rw [eq] at ok ⊢
      exact ih (front ++ [z]) ne' r ok
    · have gf : Good R h k front :=
        fun y hy => ok y (List.mem_append.mpr (Or.inl hy))
      right
      rcases step front ne gf rk with t | f
      · have tr := (ok z (List.mem_append.mpr (Or.inr (by simp)))).1
        have weak : R.r (val a (front ++ [z])) ≤ k := by
          rw [valAdd]
          exact Nat.le_trans (R.first _ _) (Nat.le_of_eq rk)
        refine ⟨front ++ [z], zs, val a (front ++ [z]), eq, ne', ?_, by omega⟩
        rw [flatAdd, flatSingle, valAdd, valOne]
        exact Tree.bin t (liftTree tr (by omega))
      · exact extendFall R f (z :: zs) (by omega)

/-- Scan a word with a final exception. This keeps the last tree inside the budget. -/
theorem peel (step : Step R h k b) (w : Word S) (z : List S × S)
    (ok : Good R h k w) (last : Tree a h z.1 z.2) :
    ∃ u : Word S, ∃ t : List S, ∃ x,
      flat (w ++ [z]) = flat u ++ t ∧
      (∀ v, v ∈ u → Tree a (h+b+1) v.1 v.2 ∧ R.r v.2 < k) ∧ Tree a (h+b+1) t x := by
  induction sizeeq : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases empty : w = []
    · subst w
      exact ⟨[],z.1,z.2,by rw [flatAdd,flatSingle],by simp,liftTree last (by omega)⟩
    have read : Tree a (h+b) (flat w) (val a w) ∨ Fall R k (h+b+1) w := by
      cases w with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨t,le⟩ := ok y (by simp)
        by_cases hy : R.r y.2 = k
        · exact advance step ys [y] (by simp) (by rw [valOne]; exact hy) ok
        · exact Or.inr ⟨[y],ys,y.2,rfl,by simp,by rw [flatSingle]; exact liftTree t (by omega),by omega⟩
    rcases read with tr | ⟨u,v,x,eq,non,tu,lt⟩
    · exact ⟨[],flat w ++ z.1,a.mul (val a w) z.2,by rw [flatAdd,flatSingle]; rfl,by simp,
        Tree.bin tr (liftTree last (by omega))⟩
    · have length : v.length < n := by
        have pos : 0 < u.length := List.length_pos_iff.mpr non
        rw [eq,List.length_append] at sizeeq
        omega
      have gv : Good R h k v :=
        fun y hy => ok y (by rw [eq]; exact List.mem_append.mpr (.inr hy))
      obtain ⟨zs,t,y,de,g,tt⟩ := ih v.length length v gv rfl
      refine ⟨(flat u,x)::zs,t,y,?_,?_,tt⟩
      · rw [eq,List.append_assoc,flatAdd,de,flatStep,List.append_assoc]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | m
        · exact ⟨tu,lt⟩
        · exact g j m
end FT.Linear
namespace FT.Linear
open FinishRank
variable {S : Type} [Fintype S] {a : Alg S}

def layer (R : Rank a) (k : Nat) : Nat :=
  (Finset.univ.filter fun x => R.r x = k).card

def mass (R : Rank a) (k : Nat) : Nat :=
  (Finset.univ.filter fun x => R.r x ≤ k).card

theorem mass_succ (R : Rank a) (k : Nat) :
    mass R (k+1) = mass R k + layer R (k+1) := by
  let s := Finset.univ.filter fun x => R.r x ≤ k+1
  have l : s.filter (fun x => R.r x ≤ k) = Finset.univ.filter (fun x => R.r x ≤ k) := by
    ext x
    simp [s]
    omega
  have r : s.filter (fun x => ¬ R.r x ≤ k) = Finset.univ.filter (fun x => R.r x = k+1) := by
    ext x
    simp [s]
    omega
  have sum : (s.filter (fun x => R.r x ≤ k)).card + (s.filter (fun x => ¬ R.r x ≤ k)).card = s.card :=
    Finset.card_filter_add_card_filter_not (fun x => R.r x ≤ k)
  rw [l,r] at sum
  exact sum.symm

def Terminal (R : Rank a) (k : Nat) : Prop :=
  ∀ (h : Nat) (w : Word S) (z : List S × S), Good R h k w → Tree a h z.1 z.2 →
    ∃ x, Tree a (h + (3 * layer R k - 1)) (flat (w ++ [z])) x

/-- h is the height already spent. Each nonempty layer consumes at most
three times its cardinality. The lowest occupied layer saves one unit. -/
theorem collect (R : Rank a)
    (same : ∀ h k, Step R h k (3 * layer R k - 1))
    (stop : ∀ k, (∀ x, k ≤ R.r x) → Terminal R k)
    (k : Nat) :
    ∀ (h : Nat) (w : Word S) (z : List S × S), Good R h k w → Tree a h z.1 z.2 →
      ∃ x, Tree a (h + (3 * mass R k - 1)) (flat (w ++ [z])) x := by
  induction k with
  | zero =>
    have eq : mass R 0 = layer R 0 := by simp [layer,mass]
    rw [eq]
    exact stop 0 (fun _ => Nat.zero_le _)
  | succ k ih =>
    intro h w z g t
    rw [mass_succ]
    by_cases nz : mass R k = 0
    · have least (x : S) : k+1 ≤ R.r x := by
        by_contra! no
        have pos : 0 < mass R k := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by omega⟩⟩
        omega
      rw [nz,Nat.zero_add]
      exact stop _ least h w z g t
    by_cases emp : layer R (k+1) = 0
    · have gg : Good R h k w := by
        intro y hy
        obtain ⟨tr,le⟩ := g _ hy
        refine ⟨tr,?_⟩
        by_contra! no
        have pos : 0 < layer R (k+1) := Finset.card_pos.mpr ⟨y.2,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by omega⟩⟩
        omega
      rw [emp,Nat.add_zero]
      exact ih h w z gg t
    obtain ⟨u,v,x,eq,hg,ht⟩ := peel (same h (k+1)) w z g t
    have gg : Good R (h+(3 * layer R (k+1)-1)+1) k u :=
      fun y hy => ⟨(hg y hy).1,Nat.le_of_lt_succ (hg y hy).2⟩
    obtain ⟨b,tb⟩ := ih _ u (v,x) gg ht
    rw [flatAdd,flatSingle] at tb
    rw [eq]
    exact ⟨b,liftTree tb (by omega)⟩

theorem fromLayers (R : Rank a)
    (same : ∀ h k, Step R h k (3 * layer R k - 1))
    (stop : ∀ k, (∀ x, k ≤ R.r x) → Terminal R k)
    (w : List S) (ne : w ≠ []) :
    ∃ x, Tree a (3 * Fintype.card S - 1) w x := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w x _ =>
    have g : Good R 0 R.bound (leaves w) := by
      intro z hz
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨Tree.leaf 0 y, Nat.le_of_lt (R.cap y)⟩
    obtain ⟨b,t⟩ := collect R same stop R.bound 0 (leaves w) ([x],x) g (Tree.leaf 0 x)
    rw [flatAdd,flatSingle,leavesFlat,Nat.zero_add] at t
    have le : mass R R.bound ≤ Fintype.card S :=
      (Finset.card_le_univ (Finset.univ.filter (fun y => R.r y ≤ R.bound)))
    exact ⟨b,liftTree t (by omega)⟩

end FT.Linear
namespace FT.Linear
open FinishRank
variable {S : Type} {a : Alg S} {R : Rank a} {h k : Nat} {w : Word S}

theorem val_le (ne : w ≠ []) (g : Good R h k w) : R.r (val a w) ≤ k := by
  cases w with
  | nil => contradiction
  | cons y ys => exact Nat.le_trans (R.first y.2 (val a ys)) (g y (by simp)).2

theorem restrictPath {us cs : List (S × S)} {p q : S × S} {z : S}
    (path : Path (Edge R h k) us p q w)
    (colors : ∀ l r, R.r l = k → R.r r = k → a.mul l r = z → (l,r) ∈ cs)
    (eq : a.mul p.1 p.2 = z) :
    Path (Edge R h k) cs p q w := by
  induction path with
  | one e => exact .one e
  | @step p q r y ys e _ tail ih =>
    have saved := e
    obtain ⟨_,le,left,right,lo,_⟩ := e
    have q1 := R.last p.1 y.2
    rw [left] at q1
    obtain ⟨_,eq2,_,lk,up⟩ := pathFacts tail
    have q2 := R.first (val a ys) r.2
    rw [eq2] at q2
    have prod : a.mul q.1 q.2 = z := by rw [← left,a.assoc,right,eq]
    exact .step saved (colors _ _ (by omega) (by omega) prod) (ih prod)

variable [Fintype S]

theorem shortPath (many : 2 ≤ w.length)
    (ok : Good (mkRank a) h k w) (rk : (mkRank a).r (val a w) = k) :
    ∃ (cs : List (S × S)) (p q : S × S), cs.length ≤ layer (mkRank a) k ∧
      Path (Edge (mkRank a) h k) cs p q w ∧ p ∈ cs := by
  cases w with
  | nil => simp at many
  | cons x xs =>
    have ne : xs ≠ [] := by intro e; simp [e] at many
    have yk := val_le ne (show Good (mkRank a) h k xs from
      fun y hy => ok y (List.mem_cons_of_mem _ hy))
    have xk := (ok x (by simp)).2
    have prod : (mkRank a).r (a.mul x.2 (val a xs)) = k := rk
    have ex : (mkRank a).r (a.mul x.2 (val a xs)) = (mkRank a).r x.2 :=
      Nat.le_antisymm ((mkRank a).first _ _) (xk.trans prod.ge)
    have ey : (mkRank a).r (a.mul x.2 (val a xs)) = (mkRank a).r (val a xs) :=
      Nat.le_antisymm ((mkRank a).last _ _) (yk.trans prod.ge)
    obtain ⟨e,f,er,_,_,_,left,right⟩ := endsForProduct a _ _ ex ey
    have l : a.mul e (val a (x::xs)) = val a (x::xs) := by
      change a.mul e (a.mul x.2 (val a xs)) = a.mul x.2 (val a xs)
      rw [← a.assoc,left]
    have r : a.mul (val a (x::xs)) f = val a (x::xs) := by
      change a.mul (a.mul x.2 (val a xs)) f = a.mul x.2 (val a xs)
      rw [a.assoc,right]
    obtain ⟨cs,len,all⟩ := countCuts a k _ rk
    have path := toPath (List.cons_ne_nil _ _) ok e f (by rw [l,rk]) (by rw [r,rk])
    rw [l,r] at path
    exact ⟨cs,_,_,len,restrictPath path all l,all _ _ (er.trans (ex.symm.trans prod)) rk l⟩

theorem smooth (a : Alg S) (h k : Nat) : Step (mkRank a) h k (3 * layer (mkRank a) k - 1) := by
  apply ordinaryWin
  intro w ne g rk
  by_cases many : 2 ≤ w.length
  · obtain ⟨cs,p,q,len,t,hp⟩ := shortPath many g rk
    exact (pathOrdinary t hp).lift (by omega)
  cases w with
  | nil => contradiction
  | cons y ys =>
    cases ys with
    | nil => exact Ordinary.leaf _ y (g y (by simp)).1
    | cons => simp at many

theorem leastAux (a : Alg S) (min : ∀ x, k ≤ (mkRank a).r x)
    (g : Good (mkRank a) h k w) (z : List S × S) (low : (mkRank a).r z.2 ≤ k)
    (t : Tree a (h+1) z.1 z.2) :
    ∃ y, Tree a (h + (3*layer (mkRank a) k - 1)) (flat (w ++ [z])) y := by
  have all : Good (mkRank a) (h+1) k (w ++ [z]) := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact ⟨liftTree (g u hu).1 (by omega),(g u hu).2⟩
    · obtain rfl := List.mem_singleton.mp hu
      exact ⟨t,low⟩
  have rk := Nat.le_antisymm (val_le (by simp) all) (min _)
  by_cases emp : w = []
  · subst w
    have pos : 0 < layer (mkRank a) k :=
      Finset.card_pos.mpr ⟨z.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_antisymm low (min _)⟩⟩
    rw [List.nil_append,flatSingle]
    exact ⟨_,liftTree t (by omega)⟩
  · have many : 2 ≤ (w ++ [z]).length := by
      have := List.length_pos_iff.mpr emp
      rw [List.length_append,List.length_singleton]
      omega
    obtain ⟨cs,p,q,len,pt,hp⟩ := shortPath many all rk
    exact ⟨_,liftTree (pathMinimum min pt hp g) (by omega)⟩

theorem least (a : Alg S) (k : Nat) (min : ∀ x, k ≤ (mkRank a).r x) :
    Terminal (mkRank a) k := by
  intro h w z g tz
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.nil_append,flatSingle]
    exact ⟨_,liftTree tz (by omega)⟩
  | append_singleton w x _ =>
    have sub : Good (mkRank a) h k w := fun y hy => g y (List.mem_append_left _ hy)
    obtain ⟨tx,lo⟩ := g x (by simp)
    obtain ⟨y,t⟩ := leastAux a min sub (x.1 ++ z.1,a.mul x.2 z.2)
      (((mkRank a).first _ _).trans lo) (Tree.bin tx tz)
    rw [flatAdd,flatSingle] at t
    rw [flatAdd,flatAdd,flatSingle,flatSingle,List.append_assoc]
    exact ⟨y,t⟩

end FT.Linear
namespace FT
theorem linear {S : Type} [Fintype S] (a : Alg S) (w : List S) (ne : w ≠ []) :
    ∃ x, Tree a (3 * Fintype.card S - 1) w x :=
  Linear.fromLayers (mkRank a) (Linear.smooth a) (Linear.least a) w ne
end FT

/-! ## Stabilization monoids and trees on the original alphabet (FGKO 3.11–3.14) -/
namespace FT.FGKO

abbrev E (M : Type) [Monoid M] := {e : M // e * e = e}

/-- The operator is defined on exactly the idempotents. -/
structure Iteration (M : Type) [Monoid M] where
  sharp : E M → E M
  rotate : ∀ x y (h : x * y * (x * y) = x * y) (g : y * x * (y * x) = y * x),
    (sharp ⟨x * y,h⟩).val * x = x * (sharp ⟨y * x,g⟩).val
  fixed : ∀ e, sharp (sharp e) = sharp e
  absorb : ∀ e, (sharp e).val * e.val = (sharp e).val

variable {M A : Type} [Monoid M] (I : Iteration M)

theorem absorbOther (e : E M) : e.val * (I.sharp e).val = (I.sharp e).val := by
  obtain ⟨x,h⟩ := e
  have g : x * x * (x * x) = x * x := by rw [h,h]
  have t := I.rotate x x g g
  have eq : (⟨x*x,g⟩ : E M) = ⟨x,h⟩ := Subtype.ext h
  rw [eq] at t
  exact t.symm.trans (I.absorb ⟨x,h⟩)

private noncomputable def extend (x : M) : M := by
  classical
  exact if h : x * x = x then (I.sharp ⟨x,h⟩).val else x

private theorem extend_eq (x : M) (h : x * x = x) :
    extend I x = (I.sharp ⟨x,h⟩).val := by
  classical
  unfold extend
  exact dite_eq_left h

/-- The natural number is a height upper bound. Weakening a bound adds no node.
A leaf carries its actual letter or the empty word. -/
inductive Factor (f : A → M) : Nat → List A → M → Prop where
  | empty : Factor f 0 [] 1
  | letter (x : A) : Factor f 0 [x] (f x)
  | weaken {h k u x} : Factor f h u x → h ≤ k → Factor f k u x
  | binary {h u v x y} :
      Factor f h u x → Factor f h v y → Factor f (h+1) (u ++ v) (x * y)
  | wide {h u v} {mid : List (List A)} (e : E M) :
      Factor f h u e.val → Factor f h v e.val → mid ≠ [] →
      (∀ w, w ∈ mid → Factor f h w e.val) →
      Factor f (h+1) (u ++ (mid.flatten ++ v)) (I.sharp e).val

variable [Fintype M]

private noncomputable def alg : Alg M where
  one := 1
  mul := (· * ·)
  sharp := extend I
  assoc := mul_assoc
  left := one_mul
  right := mul_one
  all := Finset.univ.toList
  full := by simp
  absorbL x h := by rw [extend_eq I x h]; exact I.absorb ⟨x,h⟩
  absorbR x h := by rw [extend_eq I x h]; exact absorbOther I ⟨x,h⟩
  stable x h := by rw [extend_eq I x h]; exact (I.sharp ⟨x,h⟩).property

/-- Cuts are transported along a letter map even when distinct letters have the same image. -/
private theorem splitMap {B : Type} (f : A → B) (x y : List B)
    (w : List A) (h : w.map f = x ++ y) :
    ∃ u v, u.map f = x ∧ v.map f = y ∧ w = u ++ v := by
  induction x generalizing w with
  | nil => exact ⟨[],w,rfl,by simpa using h,rfl⟩
  | cons a x ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at h
      obtain ⟨u,v,hu,hv,e⟩ := ih w h.2
      exact ⟨b::u,v,by simp [hu,h.1],hv,by rw [e]; rfl⟩

private theorem splitBlocks {B : Type} (f : A → B) (ts : List (List B))
    (w : List A) (h : w.map f = ts.flatten) :
    ∃ us : List (List A), w = us.flatten ∧ us.map (List.map f) = ts := by
  induction ts generalizing w with
  | nil => exact ⟨[],by simpa using h,rfl⟩
  | cons t ts ih =>
    rw [List.flatten_cons] at h
    obtain ⟨u,v,hu,hv,rfl⟩ := splitMap f t ts.flatten w h
    obtain ⟨us,rfl,hm⟩ := ih v hv
    exact ⟨u::us,rfl,by simp [hu,hm]⟩

private theorem pull (f : A → M) {h : Nat} {ts : List M} {z : M}
    (t : Tree (alg I) h ts z) : ∀ w : List A, w.map f = ts → Factor I f h w z := by
  induction t with
  | leaf h x =>
    intro w eq
    cases w with
    | nil => simp at eq
    | cons y w =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .weaken (.letter y) (Nat.zero_le _)
  | @bin h u v x y _ _ left right =>
    intro w eq
    obtain ⟨b,c,hb,hc,rfl⟩ := splitMap f u v w eq
    exact .binary (left b hb) (right c hc)
  | @wide h u v mid e he _ _ ne _ left right middle =>
    intro w eq
    obtain ⟨b,t,hb,ht,rfl⟩ := splitMap f u (mid.flatten ++ v) w eq
    obtain ⟨m,c,hm,hc,rfl⟩ := splitMap f mid.flatten v t ht
    obtain ⟨ms,rfl,heq⟩ := splitBlocks f mid m hm
    change Factor I f (h+1) _ (extend I e)
    rw [extend_eq I e he]
    refine .wide ⟨e,he⟩ (left b hb) (right c hc) ?_ ?_
    · intro hnil
      exact ne (by rw [← heq,hnil]; rfl)
    · intro r hr
      have mem : r.map f ∈ mid := by
        rw [← heq]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      exact middle _ mem r rfl

theorem letters (f : A → M) (w : List A) :
    ∃ h : Nat, h < 3 * Fintype.card M ∧ ∃ x : M, Factor I f h w x := by
  have pos : 0 < Fintype.card M := Fintype.card_pos
  by_cases ne : w = []
  · subst w
    exact ⟨0,by omega,1,.empty⟩
  obtain ⟨x,t⟩ := FT.linear (alg I) (w.map f) (by simpa using ne)
  exact ⟨3 * Fintype.card M - 1,by omega,x,pull I f t w rfl⟩

/-- Definition 3.13 and Theorem 3.14. Finiteness of the alphabet is unnecessary. -/
theorem theorem314 (φ : FreeMonoid A →* M) (w : List A) :
    ∃ h : Nat, h < 3 * Fintype.card M ∧ ∃ x : M,
      Factor I (fun a => φ (FreeMonoid.of a)) h w x :=
  letters I _ w

end FT.FGKO
namespace FT.Tight
/-- The group of order two, with the identity stabilization. -/
def alg : Alg Bool where
  one := false
  mul := Bool.xor
  sharp := id
  assoc := by decide
  left := by decide
  right := by decide
  all := [false,true]
  full := by decide
  absorbL := by decide
  absorbR := by decide
  stable := by decide

/-- Five ones, separated by exactly three zeros. -/
def sample : List Bool :=
  [true,false,false,false,true,false,false,false,true,false,false,false,
    true,false,false,false,true]

abbrev bits (w : List Bool) := w.count true
def charge (w : List Bool) : Bool := decide (bits w % 2 = 1)

theorem size : alg.all.Nodup ∧ alg.all.length = 2 ∧ sample.length = 17 := by decide

private theorem bitsAdd (u v : List Bool) : bits (u ++ v) = bits u + bits v := by
  simp [bits]

private theorem xorAdd (u v : List Bool) :
    charge (u ++ v) = Bool.xor (charge u) (charge v) := by
  unfold charge
  rw [bitsAdd]
  by_cases x : bits u % 2 = 1 <;> by_cases y : bits v % 2 = 1 <;>
    simp [x,y] <;> omega

private theorem onlyZero {e : Bool} (idem : alg.mul e e = e) : e = false := by
  cases e with
  | false => rfl
  | true => contradiction

private theorem chargeZero {ws : List (List Bool)}
    (all : ∀ u, u ∈ ws → charge u = false) : charge ws.flatten = false := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatten_cons,xorAdd,all _ (by simp),ih (fun z hz => all z (by simp [hz]))]
    rfl

theorem label {h : Nat} {w : List Bool} {x : Bool} (t : Tree alg h w x) : charge w = x := by
  induction t with
  | leaf _ x => cases x <;> rfl
  | bin _ _ l r => rw [xorAdd,l,r]; rfl
  | wide idm _ _ _ _ l r mids =>
    obtain rfl := onlyZero idm
    rw [xorAdd,xorAdd,l,r,chargeZero mids]
    rfl

def Inside (w : List Bool) : Prop := ∃ p q, sample = p ++ w ++ q

private theorem shorter {w v : List Bool} (s : Inside w) (x y : List Bool)
    (eq : w = x ++ v ++ y) : Inside v := by
  obtain ⟨p,q,e⟩ := s
  exact ⟨p ++ x,y ++ q,by rw [e,eq]; simp only [List.append_assoc]⟩

private theorem subLeft {u v : List Bool} (s : Inside (u ++ v)) : Inside u :=
  shorter s [] v rfl
private theorem subRight {u v : List Bool} (s : Inside (u ++ v)) : Inside v :=
  shorter s u [] (List.append_nil _).symm

private theorem interior {u v t : List Bool} {ws : List (List Bool)}
    (s : Inside (u ++ (ws.flatten ++ v))) (m : t ∈ ws) : Inside t := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  exact shorter s (u ++ l.flatten) (r.flatten ++ v) (by simp)

private theorem shortBits {w : List Bool} (s : Inside w) (le : w.length ≤ 4) :
    bits w ≤ 1 := by
  obtain ⟨p,q,eq⟩ := s
  have n := congrArg List.length eq
  rw [List.length_append,List.length_append,size.2.2] at n
  have windows : ∀ i : Fin 18, ∀ j : Fin 5,
      bits ((sample.drop i.val).take j.val) ≤ 1 := by decide +kernel
  have hi := windows ⟨p.length,by omega⟩ ⟨w.length,by omega⟩
  simpa only [eq,List.append_assoc,List.drop_left,List.take_left] using hi

private theorem bitsZero {ws : List (List Bool)}
    (all : ∀ u, u ∈ ws → bits u = 0) : bits ws.flatten = 0 := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatten_cons,bitsAdd,all _ (by simp),ih (fun z hz => all z (by simp [hz]))]

private theorem leafSize {w : List Bool} {x : Bool} (t : Tree alg 0 w x) : w.length = 1 := by
  cases t
  rfl

private theorem evenSmall {w : List Bool} {h : Nat} (t : Tree alg h w false)
    (le : bits w ≤ 1) : bits w = 0 := by
  have lab := label t
  simp only [charge,decide_eq_false_iff_not] at lab
  omega

/-- At height one a piece containing a one has length at most two.
Consequently height two allows at most one one, and height three at most two. -/
theorem low {h : Nat} {w : List Bool} {x : Bool} (t : Tree alg h w x)
    (s : Inside w) (sm : h ≤ 3) :
    bits w ≤ (if h ≤ 2 then 1 else 2) ∧ (h ≤ 1 → 0 < bits w → w.length ≤ 2) := by
  induction t with
  | leaf h x =>
    have z := shortBits s (by simp)
    constructor
    · split <;> omega
    · simp
  | @bin b u v _ _ l r il ir =>
    obtain ⟨a,la⟩ := il (subLeft s) (by omega)
    obtain ⟨c,lc⟩ := ir (subRight s) (by omega)
    rw [ite_eq_left (show b ≤ 2 by omega)] at a c
    constructor
    · split
      next bound =>
        by_cases zu : bits u = 0
        · rw [bitsAdd]; omega
        by_cases zv : bits v = 0
        · rw [bitsAdd]; omega
        apply shortBits s
        have lu := la (by omega) (by omega)
        have lv := lc (by omega) (by omega)
        rw [List.length_append]
        omega
      next => rw [bitsAdd]; omega
    · intro small _
      obtain rfl : b = 0 := by omega
      simpa only [List.length_append,leafSize l,leafSize r] using (show 1+1 ≤ 2 by decide)
  | @wide b u v ws e idem l r _ all il ir mid =>
    obtain rfl := onlyZero idem
    have hb : b ≤ 2 := by omega
    have zu := evenSmall l (by simpa only [ite_eq_left hb] using (il (subLeft s) (by omega)).1)
    have zv := evenSmall r (by
      simpa only [ite_eq_left hb] using (ir (subRight (subRight s)) (by omega)).1)
    have zm : bits ws.flatten = 0 := by
      apply bitsZero
      intro y hy
      exact evenSmall (all y hy) (by
        simpa only [ite_eq_left hb] using (mid y hy (interior s hy) (by omega)).1)
    rw [bitsAdd,bitsAdd,zu,zv,zm]
    simp

theorem lower {h : Nat} {x : Bool} (t : Tree alg h sample x) : 5 ≤ h := by
  have hi : charge sample = true := by decide
  have cnt : bits sample = 5 := by decide
  have sub : Inside sample := ⟨[],[],by simp⟩
  have ln := size.2.2
  generalize sample = w at t hi cnt sub ln
  cases t with
  | leaf => simp at ln
  | @bin b u v _ _ l r =>
    apply Classical.byContradiction
    intro bad
    have z := (low l (subLeft sub) (by omega)).1
    have y := (low r (subRight sub) (by omega)).1
    rw [bitsAdd] at cnt
    have y1 : bits u ≤ 2 := Nat.le_trans z (by split <;> omega)
    have y2 : bits v ≤ 2 := Nat.le_trans y (by split <;> omega)
    omega
  | wide idem l r ne all =>
    have lab := label (.wide idem l r ne all)
    rw [onlyZero idem,hi] at lab
    contradiction

theorem upper : ∃ x, Tree alg 5 sample x := by
  have group4 : Tree alg 2 [true,false,false,false] true :=
    Tree.bin (Tree.bin (Tree.leaf 0 true) (Tree.leaf 0 false))
      (Tree.bin (Tree.leaf 0 false) (Tree.leaf 0 false))
  have group8 := Tree.bin group4 group4
  exact ⟨true, Tree.bin (Tree.bin group8 group8) (Tree.leaf 4 true)⟩

theorem minimum : (∃ x, Tree alg 5 sample x) ∧
    ∀ {h x}, Tree alg h sample x → 5 ≤ h :=
  ⟨upper,fun t => lower t⟩

theorem noMinusTwo : ¬ ∀ w : List Bool, w ≠ [] →
    ∃ x, Tree alg (3*alg.all.length-2) w x := by
  intro claim
  obtain ⟨x,t⟩ := claim sample (by decide)
  have low := lower t
  rw [size.2.1] at low
  omega
end FT.Tight
/-! The carrier is precisely the generated extended Markov monoid. -/
namespace LT
open Graph
variable {A Q : Type} {p : Lower.Table A Q} {qs : List Q} {d : ℝ}

def GPlus (p : Lower.Table A Q) := {z : Rel Q × Rel Q // Generated p z.1 z.2}

namespace GPlus
open Lower Adapter

noncomputable instance fin [Fintype Q] (p : Table A Q) : Fintype (GPlus p) := by
  classical
  unfold GPlus Graph.Rel
  infer_instance

private def seed (p : Table A Q) (w : List A) (short : w.length ≤ 1) : GPlus p :=
  ⟨(supp p w,supp p w),.gen w short⟩

private def letter (p : Table A Q) (a : A) : GPlus p := seed p [a] (by simp)

private theorem emptySupport (s : System p qs d) : supp p [] = Eq := by
  classical
  funext i j
  let f : Q → ℝ := fun k => if k = j then 1 else 0
  have e := (Certificate.singletonMean qs s.nodup (p [] i) f j
    (by simp [f]) (by intro k ne; simp [f,ne])).1 (s.full j)
  rw [s.unit] at e
  apply propext
  change 0 < p [] i j ↔ i = j
  rw [← e]
  by_cases eq : i = j <;> simp [f,eq]

private def mult (a b : GPlus p) : GPlus p :=
  ⟨times a.val b.val,.mul a.property b.property⟩

private noncomputable def stab (e : GPlus p) : GPlus p := by
  classical
  refine ⟨if times e.val e.val = e.val then stabilize e.val else e.val,?_⟩
  by_cases h : times e.val e.val = e.val
  · rw [ite_eq_left h]
    by_cases ser : Serial e.val.1
    · rw [Adapter.stabilize,ite_eq_left ser]
      exact .stabilize e.property (idemOf (congrArg Prod.fst h)) (idemOf (congrArg Prod.snd h))
    · rw [Adapter.stabilize,ite_eq_right ser]
      exact e.property
  · rw [ite_eq_right h]
    exact e.property

private theorem stab_eq (e : GPlus p) (h : times e.val e.val = e.val) :
    (stab e).val = stabilize e.val := by
  classical
  change (if times e.val e.val = e.val then stabilize e.val else e.val) = stabilize e.val
  rw [ite_eq_left h]

private theorem laws (e : GPlus p) (h : mult e e = e) :
    mult (stab e) e = stab e ∧ mult e (stab e) = stab e ∧
    mult (stab e) (stab e) = stab e := by
  have id : times e.val e.val = e.val := congrArg Subtype.val h
  obtain ⟨l,r,z⟩ := Adapter.absorb e.val id
  refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩
  · change times (stab e).val e.val = (stab e).val
    rw [stab_eq e id,l]
  · change times e.val (stab e).val = (stab e).val
    rw [stab_eq e id,r]
  · change times (stab e).val (stab e).val = (stab e).val
    rw [stab_eq e id,z]

private noncomputable def alg [Fintype Q] (s : System p qs d) : FT.Alg (GPlus p) where
  one := seed p [] (by simp)
  mul := mult
  sharp := stab
  assoc x y z := Subtype.ext
    (Prod.ext (assocRel x.val.1 y.val.1 z.val.1) (assocRel x.val.2 y.val.2 z.val.2))
  left x := by
    apply Subtype.ext
    change times (supp p [],supp p []) x.val = x.val
    rw [emptySupport s]
    exact Prod.ext (leftRel _) (leftRel _)
  right x := by
    apply Subtype.ext
    change times x.val (supp p [],supp p []) = x.val
    rw [emptySupport s]
    exact Prod.ext (rightRel _) (rightRel _)
  all := Finset.univ.toList
  full := by simp
  absorbL e h := (laws e h).1
  absorbR e h := (laws e h).2.1
  stable e h := (laws e h).2.2

/-- Every raw subtree, regardless of how it was produced, admits the
support and probability certificates under the no-leak hypothesis. -/
theorem node (s : System p qs d) (leak : Leaktight p) {h : ℕ} {w : List A}
    {l e : Rel Q} (tx : RawTree p h w l e) :
    Generated p l e ∧ Lower.Tree p h w l e ∧ Lower.Exact p w e ∧
    ∀ i j, l i j → d ^ (2^h : ℕ) ≤ p w i j := by
  obtain ⟨g,t⟩ := labelRaw s leak tx
  exact ⟨g,t,Lower.lowerBound s.toLaw t⟩

variable [Fintype Q]

private theorem convertTree (s : System p qs d)
    {h : Nat} {ts : List (GPlus p)} {z : GPlus p} (t : FT.Tree (alg s) h ts z) :
    ∀ w : List A, w.map (letter p) = ts → RawTree p h w z.val.1 z.val.2 := by
  induction t with
  | leaf h x =>
    intro w eq
    cases w with
    | nil => simp at eq
    | cons b w =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .leaf h [b] (by simp)
  | @bin h u v x y _ _ left right =>
    intro w eq
    obtain ⟨b,c,hb,hc,rfl⟩ := splitMap (letter p) u v w eq
    exact .binary (left b hb) (right c hc)
  | @wide h u v mid e he _ _ ne _ left right middle =>
    intro w eq
    obtain ⟨b,t,hb,ht,rfl⟩ := splitMap (letter p) u (mid.flatten ++ v) w eq
    obtain ⟨m,c,hm,hc,rfl⟩ := splitMap (letter p) mid.flatten v t ht
    obtain ⟨ms,rfl,heq⟩ := splitBlocks (letter p) mid m hm
    have id : times e.val e.val = e.val := congrArg Subtype.val he
    have lo : Idempotent e.val.1 := idemOf (congrArg Prod.fst id)
    have hi : Idempotent e.val.2 := idemOf (congrArg Prod.snd id)
    have ser := (validGenerated s e.property).1
    have keep : ((alg s).sharp e).val = (Sharp e.val.1,e.val.2) := by
      classical
      change (stab e).val = _
      rw [stab_eq e id,Adapter.stabilize,ite_eq_left ser]
    rw [keep]
    refine .wide lo hi (left b hb) (right c hc) ?_ ?_
    · intro hnil
      exact ne (by rw [← heq,hnil]; rfl)
    · intro r hr
      have mem : r.map (letter p) ∈ mid := by
        rw [← heq]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      exact middle _ mem r rfl

noncomputable def height (p : Table A Q) : ℕ := 3 * Fintype.card (GPlus p) - 1

theorem height_lt (p : Table A Q) : height p < 3 * Fintype.card (GPlus p) := by
  have n : Nonempty (GPlus p) := ⟨seed p [] (by simp)⟩
  have pos := Fintype.card_pos (α := GPlus p)
  unfold height
  omega

theorem raw (s : System p qs d) (w : List A) :
    ∃ l e, RawTree p (height p) w l e := by
  by_cases ne : w = []
  · subst w
    exact ⟨_,_,.leaf _ [] (by simp)⟩
  · obtain ⟨z,hz⟩ := FT.linear (alg s) (w.map (letter p)) (by simpa using ne)
    exact ⟨z.val.1,z.val.2,convertTree s hz w rfl⟩

theorem certified (s : System p qs d) (leak : Leaktight p) (w : List A) :
    ∃ l e, Lower.Tree p (height p) w l e := by
  obtain ⟨l,e,t⟩ := raw s w
  exact ⟨l,e,(labelRaw s leak t).2⟩

theorem lower (s : System p qs d) (leak : Leaktight p) (w : List A) :
    ∃ l e, Generated p l e ∧ Lower.Exact p w e ∧
      ∀ i j, l i j → d ^ (2^(3 * Fintype.card (GPlus p) - 1) : ℕ) ≤ p w i j := by
  obtain ⟨l,e,t⟩ := raw s w
  obtain ⟨g,_,a⟩ := node s leak t
  exact ⟨l,e,g,a⟩

end GPlus
end LT
namespace LT.GPlus
open Lower Graph
variable {A Q : Type} [Fintype Q] {p : Table A Q} {qs : List Q} {d : ℝ}

/-- An ordered pair of nested relations has just three possibilities per entry. -/
theorem card_bound (s : System p qs d) :
    Fintype.card (GPlus p) ≤ 3 ^ (Fintype.card Q ^ 2) := by
  classical
  let code : GPlus p → Q × Q → Fin 3 := fun z u =>
    if z.val.1 u.1 u.2 then 2 else if z.val.2 u.1 u.2 then 1 else 0
  have lo (z : GPlus p) (i j : Q) : code z (i,j) = 2 ↔ z.val.1 i j := by
    by_cases u : z.val.1 i j
    · simp [code,u]
    · by_cases v : z.val.2 i j <;> simp [code,u,v]
  have hi (z : GPlus p) (i j : Q) : code z (i,j) ≠ 0 ↔ z.val.2 i j := by
    have sub := (validGenerated s z.property).2 i j
    by_cases u : z.val.1 i j
    · simp [code,u,sub u]
    · by_cases v : z.val.2 i j <;> simp [code,u,v]
  have inj : Function.Injective code := by
    intro z w eq
    apply Subtype.ext
    apply Prod.ext
    · funext i j
      apply propext
      rw [← lo,← lo,eq]
    · funext i j
      apply propext
      rw [← hi,← hi,eq]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,pow_two] using
    Fintype.card_le_of_injective code inj

theorem dimension (s : System p qs d) : height p < 3 ^ (Fintype.card Q ^ 2 + 1) := by
  rw [pow_succ,Nat.mul_comm]
  exact lt_of_lt_of_le (height_lt p) (Nat.mul_le_mul_left 3 (card_bound s))

theorem lower_dim (s : System p qs d) (leak : Leaktight p) (w : List A) :
    ∃ l e, Generated p l e ∧ Exact p w e ∧
      ∀ i j, l i j → d ^ (2 ^ (3 ^ (Fintype.card Q ^ 2 + 1)) : ℕ) ≤ p w i j := by
  obtain ⟨l,e,g,ex,b⟩ := lower s leak w
  refine ⟨l,e,g,ex,fun i j h => le_trans ?_ (b i j h)⟩
  apply pow_le_pow_of_le_one s.pos.le s.small
  exact Nat.pow_le_pow_right (by decide) (dimension s).le

end LT.GPlus

namespace LT.Input
open Lower Graph Sem
noncomputable section
variable {A Q : Type} [Fintype A] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : A → Matrix Q Q ℝ)

/-- Adjoining 1 makes this definition meaningful also for an empty alphabet. -/
def steps : Finset ℝ :=
  insert 1 (((Finset.univ : Finset (A × Q × Q)).image
    (fun x => P x.1 x.2.1 x.2.2)).filter (fun d => 0 < d))

def pmin : ℝ := (steps P).min' (by unfold steps; exact ⟨1,Finset.mem_insert_self ..⟩)

omit [DecidableEq Q] [Nonempty Q] in
theorem pmin_spec :
    0 < pmin P ∧ pmin P ≤ 1 ∧
    (∀ a i j, 0 < P a i j → pmin P ≤ P a i j) ∧
    (pmin P = 1 ∨ ∃ a i j, P a i j = pmin P) := by
  have m : pmin P ∈ steps P := Finset.min'_mem _ _
  have q (d : ℝ) (h : d ∈ steps P) : pmin P ≤ d := Finset.min'_le _ _ h
  unfold steps at m q
  refine ⟨?_,q 1 (Finset.mem_insert_self ..),?_,?_⟩
  · rcases Finset.mem_insert.mp m with e | pos
    · rw [e]; exact one_pos
    · exact (Finset.mem_filter.mp pos).2
  · intro a i j pos
    exact q _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a,i,j),Finset.mem_univ _,rfl⟩,pos⟩))
  · rcases Finset.mem_insert.mp m with e | m
    · exact .inl e
    obtain ⟨⟨a,i,j⟩,_,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp m).1
    exact .inr ⟨a,i,j,he⟩

theorem minSystem (sto : Stochastic P) :
    Nonempty (System (table P) (states Q) (pmin P)) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  obtain ⟨pos,small,least,_⟩ := pmin_spec P
  refine ⟨{ s with pos := pos, small := small, leaf := ?_ }⟩
  intro w hw i j
  cases w with
  | nil =>
    by_cases e : i = j
    · subst j; simpa [table] using small
    · simp [table,e]
  | cons a w =>
    have nil : w = [] := by simpa using hw
    subst w
    simpa [table] using least a i j

theorem fgko314 (sto : Stochastic P) :
    GPlus.height (table P) < 3 * Fintype.card (GPlus (table P)) ∧
    ∀ w, ∃ l e, RawTree (table P) (GPlus.height (table P)) w l e := by
  obtain ⟨s⟩ := minSystem P sto
  exact ⟨GPlus.height_lt _, GPlus.raw s⟩

theorem fgko315 (sto : Stochastic P) (safe : RealLeaktight (table P)) (w : List A) :
    ∃ l e, Generated (table P) l e ∧ Exact (table P) w e ∧
      ∀ i j, l i j → pmin P ^ (2 ^ (3 ^ (Fintype.card Q ^ 2 + 1)) : ℕ) ≤ table P w i j := by
  obtain ⟨s⟩ := minSystem P sto
  exact GPlus.lower_dim s (Sem.toAlgebraic s (Sem.semantic_iff_real.mpr safe)) w

theorem generatedFloor (sto : Stochastic P) (safe : RealLeaktight (table P)) (w : List A) :
    ∃ l e, Generated (table P) l e ∧ Exact (table P) w e ∧
      ∀ i j, l i j → pmin P ^ (2 ^ (3 * Fintype.card (GPlus (table P)) - 1) : ℕ) ≤ table P w i j := by
  obtain ⟨s⟩ := minSystem P sto
  exact GPlus.lower s (Sem.toAlgebraic s (Sem.semantic_iff_real.mpr safe)) w
end
end LT.Input

namespace LT.ShortWitness
open LT.Lower LT.Graph LT.Poly Real
variable {A Q : Type} [Fintype Q] {p : Table A Q} {qs : List Q} {d : ℝ}
theorem explicitCover (s : System p qs d) (safe : Sem.RealLeaktight p) :
    let H := GPlus.height p
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K : ℕ, 2 ≤ K ∧ (K:ℝ) ≤ C*(1+log (1/ε)) ∧
      B K (Rho d H) H < ε ∧
      (((2*K)^H:ℕ):ℝ) ≤ (2*C)^H*(1+log (1/ε))^H ∧
      Cover p qs ((2*K)^H) (B K (Rho d H) H) := by
  let H := GPlus.height p
  have f := GPlus.certified s (Sem.toAlgebraic s (Sem.semantic_iff_real.mpr safe))
  obtain ⟨nn,lt⟩ := rhoBounds s H
  obtain ⟨C,pos,bound⟩ := ShortCover.cutoff H (Rho d H) nn lt
  refine ⟨C,pos,?_⟩
  intro ε ep e1
  obtain ⟨K,k,kc,err,len⟩ := bound ε ep e1
  exact ⟨K,k,kc,by rw [Bclosed k]; exact err,len,allCover s f k le_rfl⟩

theorem explicitWitness (s : System p qs d) (safe : Sem.RealLeaktight p) :
    let H := GPlus.height p
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ w, ∃ r : List A, r.Sublist w ∧
        (r.length:ℝ) ≤ C * (1+log (1/ε))^H ∧ supp p r = supp p w ∧
        ∀ i, RowL1 p qs w r i < ε := by
  let H := GPlus.height p
  obtain ⟨C,c,h⟩ := explicitCover s safe
  refine ⟨(2*C)^H,by positivity,?_⟩
  intro ε ep e1 w
  obtain ⟨K,_,_,err,len,F,_,allF,hit⟩ := h ε ep e1
  obtain ⟨U,hu,hw⟩ := hit w
  obtain ⟨_,_,_,_,r,_,le,good⟩ := allF U hu
  obtain ⟨sub,eq,row⟩ := good w hw
  exact ⟨r,sub,le_trans (Nat.cast_le.mpr le) len,eq,fun i => lt_of_le_of_lt (row i) err⟩


end LT.ShortWitness
namespace LT.Input
open LT.Lower LT.Sem
variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty Q]
  (P : A → Matrix Q Q ℝ)
theorem explicitSubsequence (h : Stochastic P) (safe : RealLeaktight (table P)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ w, ∃ r : List A, r.Sublist w ∧
        (r.length : ℝ) ≤ C * (1+Real.log (1/ε))^(3 * Fintype.card (GPlus (table P)) - 1) ∧
        (∀ i j, 0 < table P r i j ↔ 0 < table P w i j) ∧
        ∀ i, ∑ j, |table P w i j - table P r i j| < ε := by
  obtain ⟨_,⟨s⟩⟩ := supplies P h
  obtain ⟨C,hc,t⟩ := ShortWitness.explicitWitness s safe
  refine ⟨C,hc,?_⟩
  intro ε ep e1 w
  obtain ⟨r,sub,b,eq,row⟩ := t ε ep e1 w
  refine ⟨r,sub,b,?_,?_⟩
  · intro i j
    change supp (table P) r i j ↔ supp (table P) w i j
    rw [eq]
  · intro i
    have f (a : Q → ℝ) (xs : List Q) :
        mass a xs = mean a (fun _ => 1) xs := by
      induction xs with
      | nil => rfl
      | cons k xs ih => rw [mass,mean,mul_one,ih]
    simpa only [ShortWitness.RowL1,f,meanSum,mul_one] using row i
end LT.Input


namespace LT.SwapHeight
open Graph Lower FT.Tight
noncomputable section

def P (a : Bool) : Matrix Bool Bool ℝ :=
  Matrix.of (fun i j => if j = Bool.xor i a then 1 else 0)

theorem stochastic : Input.Stochastic P := by
  constructor
  · intro a i j
    simp only [P,Matrix.of_apply]
    split <;> simp
  · intro a i
    simp [P]

def bit (b : Bool) : Rel Bool := fun i j => j = Bool.xor i b

private theorem distinguish : Function.Injective bit := by
  intro x y eq
  have h : bit y false x := by rw [← eq]; simp [bit]
  simpa [bit] using h

private theorem mult (x y : Bool) : comp (bit x) (bit y) = bit (Bool.xor x y) := by
  funext i j
  apply propext
  simp [bit,comp]

private theorem idemFalse {x : Bool} (ii : Idempotent (bit x)) : x = false := by
  have same : bit x = comp (bit x) (bit x) := funext fun i =>
    funext fun j => propext (ii i j)
  rw [mult] at same
  have h := distinguish same
  simpa using h

private theorem fixed (x : Bool) : Sharp (bit x) = bit x := by
  funext i j
  apply propext
  refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
  intro k hk
  change k = Bool.xor j x at hk
  simp [bit,hk]

private theorem seed (a : Bool) : supp (Input.table P) [a] = bit a := by
  funext i j
  apply propext
  by_cases c : j = Bool.xor i a <;> simp [supp,Input.table,P,bit,c]

private theorem unit : supp (Input.table P) [] = bit false := by
  funext i j
  apply propext
  by_cases c : i = j
  · subst j; simp [supp,Input.table,bit]
  · simp [supp,Input.table,bit,c,Ne.symm c]

theorem generated {l e : Rel Bool} (g : Generated (Input.table P) l e) :
    ∃ x, l = bit x ∧ e = bit x := by
  induction g with
  | gen w h =>
    cases w with
    | nil => exact ⟨false,unit,unit⟩
    | cons x xs =>
      obtain rfl : xs = [] := by simpa using h
      exact ⟨x,seed _,seed _⟩
  | mul _ _ l r =>
    obtain ⟨x,rfl,rfl⟩ := l
    obtain ⟨y,rfl,rfl⟩ := r
    exact ⟨_,mult x y,mult x y⟩
  | stabilize _ _ _ ih =>
    obtain ⟨x,rfl,rfl⟩ := ih
    exact ⟨x,fixed _,rfl⟩

theorem safe : Leaktight (Input.table P) := by
  intro l e g _ _
  obtain ⟨x,rfl,rfl⟩ := generated g
  exact fun _ _ _ _ p => p

private def rep (x : Bool) : GPlus (Input.table P) :=
  ⟨(bit x,bit x),by
    change Generated (Input.table P) (bit x) (bit x)
    rw [← seed]
    exact .gen [x] (by simp)⟩

theorem cardinal : Fintype.card (GPlus (Input.table P)) = 2 := by
  have bij : Function.Bijective rep := by
    constructor
    · intro x y eq
      exact distinguish (congrArg (fun z : GPlus (Input.table P) => z.val.1) eq)
    · intro z
      obtain ⟨x,l,e⟩ := generated z.property
      exact ⟨x,Subtype.ext (Prod.ext l.symm e.symm)⟩
  rw [← Fintype.card_congr (Equiv.ofBijective rep bij)]
  simp

/-- Suppress empty leaves before reading a group-labelled tree. -/
def Fits (h : ℕ) (w : List Bool) (x : Bool) :=
  (w = [] ∧ x = false) ∨ FT.Tree alg h w x

private theorem join {h : ℕ} {u v : List Bool} {x y : Bool}
    (left : Fits h u x) (right : Fits h v y) : Fits (h+1) (u ++ v) (Bool.xor x y) := by
  rcases left with ⟨rfl,rfl⟩|l
  · rcases right with ⟨rfl,rfl⟩|r
    · exact .inl ⟨rfl,rfl⟩
    · simp only [List.nil_append,Bool.false_xor]
      exact .inr (FT.liftTree r (Nat.le_succ _))
  rcases right with ⟨rfl,rfl⟩|r
  · simp only [List.append_nil,Bool.xor_false]
    exact .inr (FT.liftTree l (Nat.le_succ _))
  · exact .inr (.bin l r)

private theorem prune {h : ℕ} {ws : List (List Bool)}
    (all : ∀ w, w ∈ ws → Fits h w false) :
    ∃ us : List (List Bool), ws.flatten = us.flatten ∧
      ∀ w, w ∈ us → FT.Tree alg h w false := by
  induction ws with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons v vs ih =>
    obtain ⟨us,e,trees⟩ := ih (fun w m => all w (by simp [m]))
    rcases all v (by simp) with ⟨rfl,_⟩|t
    · exact ⟨us,by simp [e],trees⟩
    · refine ⟨v :: us,by simp [e],?_⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact t
      · exact trees _ m

private theorem packZero {h : ℕ} {ws : List (List Bool)}
    (all : ∀ w, w ∈ ws → Fits h w false) : Fits (h+1) ws.flatten false := by
  obtain ⟨us,e,trees⟩ := prune all
  rw [e]
  by_cases ne : us = []
  · exact .inl ⟨by simp [ne],rfl⟩
  · have z := FT.pack (show alg.mul false false = false by rfl) ne trees
    exact .inr (z.resolve_right (fun a => a.1 rfl))

theorem convert {h : ℕ} {w : List Bool} {l e : Rel Bool}
    (t : RawTree (Input.table P) h w l e) : ∃ x, e = bit x ∧ Fits h w x := by
  induction t with
  | leaf h w short =>
    cases w with
    | nil => exact ⟨false,unit,.inl ⟨rfl,rfl⟩⟩
    | cons x xs =>
      obtain rfl : xs = [] := by simpa using short
      exact ⟨x,seed _,.inr (.leaf h x)⟩
  | binary _ _ il ir =>
    obtain ⟨x,rfl,l⟩ := il
    obtain ⟨y,rfl,r⟩ := ir
    exact ⟨_,mult x y,join l r⟩
  | @wide b u v ws l e _ ie _ _ _ _ left right mid =>
    obtain ⟨x,rfl,t⟩ := left
    obtain rfl := idemFalse ie
    obtain ⟨y,eq,r⟩ := right
    obtain rfl := (distinguish eq).symm
    have all : ∀ z, z ∈ u :: (ws ++ [v]) → Fits b z false := by
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact t
      rcases List.mem_append.mp m with m|m
      · obtain ⟨a,ha,ta⟩ := mid z m
        obtain rfl := (distinguish ha).symm
        exact ta
      · obtain rfl := List.mem_singleton.mp m
        exact r
    exact ⟨false,rfl,by simpa using packZero all⟩

theorem lower {h : ℕ} {l e : Rel Bool} (t : RawTree (Input.table P) h sample l e) :
    5 ≤ h := by
  obtain ⟨x,_,alt⟩ := convert t
  exact FT.Tight.lower (alt.resolve_left (fun z => (by decide : sample ≠ []) z.1))

theorem minimum : (∃ l e, RawTree (Input.table P) 5 sample l e) ∧
    ∀ {h l e}, RawTree (Input.table P) h sample l e → 5 ≤ h := by
  have z := RawTree.leaf (p := Input.table P) 0 [false] (by simp)
  have o := RawTree.leaf (p := Input.table P) 0 [true] (by simp)
  have full := RawTree.leaf (p := Input.table P) 4 [true] (by simp)
  have g := RawTree.binary (RawTree.binary o z) (RawTree.binary z z)
  have p := RawTree.binary g g
  exact ⟨⟨_,_,RawTree.binary (RawTree.binary p p) full⟩,fun t => lower t⟩

theorem noMinusTwo : ¬ ∃ l e, RawTree (Input.table P)
    (3*Fintype.card (GPlus (Input.table P))-2) sample l e := by
  rintro ⟨l,e,t⟩
  have bound := lower t
  rw [cardinal] at bound
  omega
end
end LT.SwapHeight
namespace LT.SwapHeight
open FT.Tight

/-- Every word of length at most two to the power h admits a binary
factorization of height at most h, including empty leaves. -/
theorem binaryCapacity {A Q : Type} (p : Lower.Table A Q) (h : ℕ)
    (w : List A) (len : w.length ≤ 2^h) : ∃ l e, RawTree p h w l e := by
  induction h generalizing w with
  | zero => exact ⟨_,_,RawTree.leaf _ _ (by simpa using len)⟩
  | succ h ih =>
    have left : (w.take (2^h)).length ≤ 2^h := by rw [List.length_take]; omega
    have right : (w.drop (2^h)).length ≤ 2^h := by
      rw [List.length_drop]
      rw [Nat.pow_succ] at len
      omega
    obtain ⟨l,e,t⟩ := ih _ left
    obtain ⟨r,f,u⟩ := ih _ right
    have j := RawTree.binary t u
    rw [List.take_append_drop] at j
    exact ⟨_,_,j⟩

/-- The displayed witness has the least possible length forcing height five. -/
theorem shortest :
    (¬∃ l e, RawTree (Input.table P) 4 sample l e) ∧
    ∀ w : List Bool, w.length < sample.length → ∃ l e, RawTree (Input.table P) 4 w l e := by
  constructor
  · rintro ⟨l,e,t⟩
    have bad := lower t
    omega
  · intro w n
    rw [size.2.2] at n
    exact binaryCapacity _ _ _ (by omega)
end LT.SwapHeight
namespace LT.SwapHeight

theorem realSafe : Sem.RealLeaktight (Input.table P) := by
  obtain ⟨_,⟨s⟩⟩ := Input.supplies P stochastic
  exact Sem.semantic_iff_real.mp (Sem.toSemantic s safe)

private theorem unitLetter : P false = 1 := by
  ext i j
  cases i <;> cases j <;> simp [P]

private theorem twice : P true * P true = 1 := by
  ext i j
  cases i <;> cases j <;> simp [P,Matrix.mul_apply]

/-- Despite the optimal height five, every input admits an exact subword of length at most one. -/
theorem exactSubsequence (w : List Bool) :
    ∃ r : List Bool, r.Sublist w ∧ r.length ≤ 1 ∧ Input.table P r = Input.table P w := by
  have dichotomy : (w.map P).prod = 1 ∨ ((w.map P).prod = P true ∧ true ∈ w) := by
    induction w with
    | nil => exact Or.inl rfl
    | cons a xs ih =>
      rw [List.map_cons,List.prod_cons]
      cases a with
      | false =>
        rw [unitLetter,one_mul]
        exact ih.imp_right (fun t => ⟨t.1,List.mem_cons_of_mem _ t.2⟩)
      | true =>
        rcases ih with e | ⟨e,_⟩
        · exact Or.inr ⟨by rw [e,mul_one],by simp⟩
        · exact Or.inl (by rw [e,twice])
  rcases dichotomy with e | ⟨e,mem⟩
  · refine ⟨[],List.nil_sublist _,by simp,?_⟩
    funext i j
    simp [Input.table,e]
  · refine ⟨[true],List.singleton_sublist.mpr mem,by simp,?_⟩
    funext i j
    simp [Input.table,e]
end LT.SwapHeight

/-! Reproducibility checks. -/
namespace PaperChecks
theorem pureControl (p : Prop) (hp : p) : p := hp
theorem extControl (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem choiceControl {α : Type} (h : Nonempty α) : Nonempty α := ⟨Classical.choice h⟩
theorem funControl {α : Type} (f g : α → α) (h : ∀ x, f x = g x) : f = g := funext h
end PaperChecks

#check LT.Input.fourWay
#check LT.Input.csl
#check LT.Input.omegaIff
#check LT.Quant.profinite
#check LT.Paths.levelsOfDepth
#check LT.Paths.probeBounds
#check LT.Quant.exactLiveLower
#check LT.Quant.safeMemory
#check LT.Quant.leastCost
#check LT.Quant.regimes
#check LT.Quant.generalToLive
#check LT.Paths.diagonalIff
#check LT.Paths.gridIff
#check LT.Poly.separator
#print axioms PaperChecks.pureControl
#print axioms PaperChecks.extControl
#print axioms PaperChecks.choiceControl
#print axioms PaperChecks.funControl
#print axioms FT.bounded
#print axioms LT.factorizeSystem
#print axioms LT.Sem.characterization
#print axioms LT.Sem.semantic_matrix
#print axioms LT.Sem.semantic_regular
#print axioms LT.Inv.matrixIff
#print axioms LT.Inv.twoCuts
#print axioms LT.Inv.factorialIff
#print axioms LT.Sem.semantic_iff_real
#print axioms LT.Sem.semantic_real_regular
#print axioms LT.Sem.realAllIff
#print axioms LT.Sem.realMatrixIff
#print axioms LT.Closure.uniformLimit
#print axioms LT.Closure.omegaIff
#print axioms LT.Inv.longBoth
#print axioms LT.Spec.gapAt
#print axioms LT.Spec.noWindow
#print axioms LT.Closure.gapIff
#print axioms LT.Probe.homo
#print axioms LT.Probe.layers
#print axioms LT.Probe.repeatClose
#print axioms LT.Probe.gap_of_terminal
#print axioms LT.Probe.singleIff
#print axioms LT.Probe.probe82
#print axioms LT.Bundle.disk
#print axioms LT.Bundle.spectralIff
#print axioms LT.Bundle.fourWay
#print axioms LT.Input.supplies
#print axioms LT.Input.fourWay
#print axioms LT.Input.omegaIff
#print axioms LT.Input.csl
#print axioms LT.Inv.errorFloor
#print axioms LT.Inv.singletonIff
#print axioms LT.Inv.algebraicIff
#print axioms LT.Inv.allIff
#print axioms LT.Inv.emptyAccept
#print axioms LT.Count.lower4
#print axioms LT.Count.lower_bits
#print axioms LT.QSpec.scalarSep
#print axioms LT.QSpec.radialSep
#print axioms LT.QSpec.chooseT
#print axioms LT.QSpec.separate
#print axioms LT.QSpec.perturb
#print axioms LT.QSpec.separateNear
#print axioms LT.QSpec.crossing
#print axioms LT.QSpec.rootFromCoeff
#print axioms LT.QSpec.compareRoots
#print axioms LT.QSpec.tilt_nn
#print axioms LT.QSpec.shifted_eq
#print axioms LT.QSpec.shifted_nn
#print axioms LT.QSpec.coeff_update
#print axioms LT.QSpec.coeff_compare
#print axioms LT.QSpec.chain
#print axioms LT.QSpec.fromSeries
#print axioms LT.QSpec.shiftedLip
#print axioms LT.QSpec.logScale
#print axioms LT.QSpec.jump
#print axioms LT.Quant.fixedTape
#print axioms LT.Quant.goodCube
#print axioms LT.Quant.cubeLower
#print axioms LT.Quant.everyLeak
#print axioms LT.Quant.exactRounds
#print axioms LT.Quant.confidenceFirst
#print axioms LT.Quant.minBound
#print axioms LT.Quant.exactBound
#print axioms LT.Quant.profileLevels
#print axioms LT.Quant.dyadicLevels
#print axioms LT.Rounding.bill_charge
#print axioms LT.Rounding.singleAt
#print axioms LT.Rounding.sealed
#print axioms LT.Rounding.logWidth
#print axioms LT.Value.mixedRegular
#print axioms LT.Value.valueInterval
#print axioms LT.Paths.powerLimit
#print axioms LT.Paths.mulFast
#print axioms LT.Paths.powerSweep
#print axioms LT.Paths.fastLimit
#print axioms LT.Paths.edge
#print axioms LT.Paths.traceMul
#print axioms LT.Paths.traceSharp
#print axioms LT.Paths.link
#print axioms LT.Paths.riseOfLeak
#print axioms LT.Paths.levelsOfDepth
#print axioms LT.Paths.levelsOfLeak
#print axioms LT.Paths.probeBounds
#print axioms LT.Paths.sweepAccuracy
#print axioms LT.Sampling.Law.stepIid
#print axioms LT.Sampling.hoeffding
#print axioms LT.Sampling.sampleSize_bound
#print axioms LT.Sampling.count_perm
#print axioms LT.Sampling.transition_eq
#print axioms LT.Sampling.walk_eq
#print axioms LT.Sampling.sampling
#print axioms LT.Sampling.Probe.firstCharge
#print axioms LT.Sampling.Probe.upper
#print axioms LT.Sampling.Probe.tapeUpper
#print axioms LT.Speed.powerGap
#print axioms LT.Speed.uniform
#print axioms LT.Sem.fibresLeaktight
#print axioms LT.Closure.omegaMem
#print axioms LT.Closure.omegaIdem
#print axioms LT.Closure.retractionIff
#print axioms LT.Prof.unique
#print axioms LT.Prof.homIff
#print axioms LT.Small.atMostOne
#print axioms LT.Small.smallStates
#print axioms LT.Quant.rateLower
#print axioms LT.Quant.rateUpper
#print axioms LT.Quant.uniformRate
#print axioms LT.Quant.uniformLive
#print axioms LT.Quant.tight
#print axioms LT.Quant.confidenceTable
#print axioms LT.Quant.exactLiveLower
#print axioms LT.Quant.liveTight
#print axioms LT.Quant.regimes
#print axioms LT.Quant.profinite
#print axioms LT.Quant.finiteSignatures
#print axioms LT.Quant.reduceTape
#print axioms LT.Quant.generalToLive
#print axioms LT.Quant.safeMemory
#print axioms LT.Quant.leastCost
#print axioms LT.Paths.traceClasses
#print axioms LT.Paths.moreClasses
#print axioms LT.Paths.traceJump
#print axioms LT.Paths.diagonalWindow
#print axioms LT.Paths.diagonalFloor
#print axioms LT.Paths.eighthFloor
#print axioms LT.Paths.diagonalGrid
#print axioms LT.Paths.diagonalIff
#print axioms LT.Paths.gridIff
#print axioms LT.Poly.regular
#print axioms LT.Poly.concat
#print axioms LT.Poly.wide
#print axioms LT.Poly.polySeparation
#print axioms LT.Poly.separator
#check LT.Simon.simpleMatrix
#check LT.Simon.simpleRegular
#check LT.Prof.universal
#check LT.Quant.measureLeastCost
#check LT.SF.separator
#check LT.SF.matrix
#check LT.Input.simonCsl
#check LT.Input.shortSubsequence
#check LT.ShortWitness.leaktightCover
#check LT.ShortWitness.leaktightWitness
#print axioms LT.Adapter.simpleTrees
#print axioms LT.Simon.uniformFloor
#print axioms LT.Simon.realizedGood
#print axioms LT.Simon.collisionEffect
#print axioms LT.Simon.jointEffect
#print axioms LT.Simon.uniformGroup
#print axioms LT.Simon.packBlocks
#print axioms LT.Simon.window
#print axioms LT.Simon.simpleUniform
#print axioms LT.Simon.simpleMatrix
#print axioms LT.Simon.simpleRegular
#print axioms LT.Prof.free
#print axioms LT.Prof.freeUnique
#print axioms LT.Prof.wordResidual
#print axioms LT.Prof.universal
#print axioms LT.Quant.measurableSignatures
#print axioms LT.Quant.reduceMeasure
#print axioms LT.Quant.discreteTape
#print axioms LT.Quant.liveToMeasure
#print axioms LT.Quant.measureFeasibleIff
#print axioms LT.Quant.measureLeastCost
#print axioms LT.Quant.measureSafeMemory
#print axioms LT.Quant.measureExactLower
#print axioms LT.SF.fibres
#print axioms LT.SF.inverse
#print axioms LT.SF.monoidFibres
#print axioms LT.SF.ofPoly
#print axioms LT.SF.separator
#print axioms LT.SF.Expr.rightWord
#print axioms LT.SF.residual
#print axioms LT.SF.matrix
#print axioms LT.Input.simonMatrix
#print axioms LT.Input.simonCsl
#print axioms LT.Input.shortSubsequence
#print axioms LT.ShortCover.cutoff
#print axioms LT.ShortWitness.localTree
#print axioms LT.ShortWitness.treePattern
#print axioms LT.ShortWitness.treeWitness
#print axioms LT.ShortWitness.allCover
#print axioms LT.ShortWitness.countPatterns
#print axioms LT.ShortWitness.polylogCover
#print axioms LT.ShortWitness.leaktightCover
#print axioms LT.ShortWitness.leaktightWitness


#check FT.linear
#check FT.FGKO.theorem314
#check FT.Tight.minimum
#check FT.Tight.noMinusTwo
#check LT.GPlus.card_bound
#check LT.GPlus.node
#check LT.Input.fgko314
#check LT.Input.fgko315
#check LT.Input.generatedFloor
#check LT.Input.explicitSubsequence
#check LT.SwapHeight.realSafe
#check LT.SwapHeight.cardinal
#check LT.SwapHeight.minimum
#check LT.SwapHeight.noMinusTwo
#check LT.SwapHeight.shortest
#check LT.SwapHeight.exactSubsequence
#print axioms FT.mkRank
#print axioms FT.endsForProduct
#print axioms FT.countCuts
#print axioms FT.ordinaryWin
#print axioms FT.Ordinary.minimum
#print axioms FT.pathInternal
#print axioms FT.splitInitial
#print axioms FT.pathOrdinary
#print axioms FT.pathMinimum
#print axioms FT.linear
#print axioms FT.Linear.advance
#print axioms FT.Linear.peel
#print axioms FT.Linear.mass_succ
#print axioms FT.Linear.collect
#print axioms FT.Linear.fromLayers
#print axioms FT.Linear.restrictPath
#print axioms FT.Linear.shortPath
#print axioms FT.Linear.smooth
#print axioms FT.Linear.leastAux
#print axioms FT.Linear.least
#print axioms FT.FGKO.absorbOther
#print axioms FT.FGKO.letters
#print axioms FT.FGKO.theorem314
#print axioms FT.Tight.size
#print axioms FT.Tight.label
#print axioms FT.Tight.low
#print axioms FT.Tight.lower
#print axioms FT.Tight.upper
#print axioms FT.Tight.minimum
#print axioms FT.Tight.noMinusTwo
#print axioms LT.GPlus.height_lt
#print axioms LT.GPlus.node
#print axioms LT.GPlus.raw
#print axioms LT.GPlus.certified
#print axioms LT.GPlus.lower
#print axioms LT.GPlus.card_bound
#print axioms LT.GPlus.dimension
#print axioms LT.GPlus.lower_dim
#print axioms LT.Input.pmin_spec
#print axioms LT.Input.minSystem
#print axioms LT.Input.fgko314
#print axioms LT.Input.fgko315
#print axioms LT.Input.generatedFloor
#print axioms LT.Input.explicitSubsequence
#print axioms LT.ShortWitness.explicitCover
#print axioms LT.ShortWitness.explicitWitness
#print axioms LT.SwapHeight.stochastic
#print axioms LT.SwapHeight.generated
#print axioms LT.SwapHeight.safe
#print axioms LT.SwapHeight.cardinal
#print axioms LT.SwapHeight.convert
#print axioms LT.SwapHeight.lower
#print axioms LT.SwapHeight.minimum
#print axioms LT.SwapHeight.noMinusTwo
#print axioms LT.SwapHeight.realSafe
#print axioms LT.SwapHeight.binaryCapacity
#print axioms LT.SwapHeight.shortest
#print axioms LT.SwapHeight.exactSubsequence

/-! ## Matrix idempotence in the definition of a leak

A leak with only idempotent limit support can be replaced by one whose
limiting matrix is itself idempotent. This changes the word sequence.
-/
namespace LT.LeakBridge

open LT.QSpec LT.Paths LT.Graph Filter Topology LT.Input LT.Lower LT.Inv LT.Sem

variable {A Q : Type} [Fintype Q] [DecidableEq Q]

/-- The limit is idempotent under real matrix multiplication. -/
def MatrixLeak (p : Table A Q) (w : ℕ → List A) : Prop :=
  (∀ n, Idempotent (supp p (w n))) ∧
  ∃ M : Q → Q → ℝ, RealConverges p w M ∧ Matrix.of M * Matrix.of M = Matrix.of M ∧
    ∃ i j, Recurrent (fun a b => 0 < M a b) i ∧ Recurrent (fun a b => 0 < M a b) j ∧
      M i j = 0 ∧ ∀ n, 0 < p (w n) i j

def MatrixLeaktight (p : Table A Q) : Prop := ∀ w, ¬ MatrixLeak p w

variable (P : A → Matrix Q Q ℝ)

private theorem limitRows (sto : Stochastic P) {w : ℕ → List A} {Y : Q → Q → ℝ}
    (conv : RealConverges (table P) w Y) : Rows (Matrix.of Y) := by
  have cv (i j : Q) : Tendsto (fun n => table P (w n) i j) atTop (𝓝 (Y i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv i) j
  refine ⟨fun i j => ge_of_tendsto (cv i j)
    (Eventually.of_forall (fun n => (row P sto (w n) i).1 j)),?_⟩
  intro i
  have u : Tendsto (fun n => ∑ j, table P (w n) i j) atTop (𝓝 (∑ j, Y i j)) :=
    tendsto_finsetSum _ (fun j _ => cv i j)
  simp only [fun n => (row P sto (w n) i).2] at u
  exact tendsto_nhds_unique u tendsto_const_nhds

theorem matrixLeak_to_real (sto : Stochastic P) {w : ℕ → List A}
    (h : MatrixLeak (table P) w) : RealLeak (table P) w := by
  obtain ⟨words,Y,conv,idem,rest⟩ := h
  have hy := limitRows P sto conv
  have su : Supports (Matrix.of Y) (fun i j => 0 < Y i j) := fun _ _ => Iff.rfl
  have prod := supportsMul hy hy su su
  rw [idem] at prod
  exact ⟨words,Y,conv,fun i j => (prod i j).symm,rest⟩

private theorem limitIdem (Y Z : Matrix Q Q ℝ)
    (cv : ∀ i j, Tendsto (fun n : ℕ => (Y^n) i j) atTop (𝓝 (Z i j))) :
    Z * Z = Z := by
  ext i j
  have lim : Tendsto (fun n : ℕ => (Y^n * Y^n) i j) atTop (𝓝 ((Z*Z) i j)) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ (fun k _ => (cv i k).mul (cv k j))
  simp only [← pow_add] at lim
  have step : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  exact tendsto_nhds_unique lim ((cv i j).comp step)

variable [Nonempty Q] [Fintype A]

/-- Select a sufficiently late input separately for each positive exponent.
Continuity here is only for a fixed finite power. -/
theorem realLeak_to_matrix (sto : Stochastic P) {w : ℕ → List A}
    (h : RealLeak (table P) w) : ∃ v, MatrixLeak (table P) v := by
  obtain ⟨idems,Y,conv,il,r,q,hr,hq,rq,edge⟩ := h
  let l := fun i j => 0 < Y i j
  let X := fun n => ((w n).map P).prod
  have hy := limitRows P sto conv
  obtain ⟨Z,hz,zlim⟩ := settled (Matrix.of Y) hy l il (fun _ _ => Iff.rfl)
  have idz := limitIdem (Matrix.of Y) Z zlim
  have recZ (i : Q) (hi : Recurrent l i) : Recurrent (fun a b => 0 < Z a b) i :=
    fun j ij => (hz.2.1 j i).mp ⟨hi j ((hz.2.1 i j).mpr ij).1,hi⟩
  have zero : Z r q = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hz.1.1 r q)
    intro pos
    have bad : 0 < Y r q := ((hz.2.1 r q).mpr pos).1
    exact bad.ne' rq
  let a := fun k : ℕ => (1:ℝ) / ((k:ℝ)+1)
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (k : ℕ) : ∃ n : ℕ, ∀ i j,
      dist ((X n ^ (k+1)) i j) ((Matrix.of Y ^ (k+1)) i j) < a k := by
    apply Eventually.exists (f := atTop)
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have lim : Tendsto (fun n => (X n ^ (k+1)) i j) atTop
        (𝓝 ((Matrix.of Y ^ (k+1)) i j)) :=
      (LT.Closure.contPower (k+1) i j).continuousAt.tendsto.comp conv
    exact Metric.tendsto_nhds.mp lim (a k) (by unfold a; positivity)
  choose f late using pick
  let v := fun k => blocks (w (f k)) (k+1)
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  have same (k : ℕ) : supp (table P) (v k) = supp (table P) (w (f k)) := by
    apply ShortWitness.exactEq.mp
    exact LT.Inv.longExact s (w := w (f k)) (fun _ _ => Iff.rfl) (idems (f k)) k
  refine ⟨v,fun k => by rw [same]; exact idems _,fun i j => Z i j,?_,idz,
    r,q,recZ r hr,recZ q hq,zero,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply Metric.tendsto_nhds.mpr
    intro t ht
    have tail : Tendsto (fun k : ℕ => ((Matrix.of Y)^(k+1)) i j) atTop (𝓝 (Z i j)) :=
      (zlim i j).comp (tendsto_add_atTop_nat 1)
    filter_upwards [a0.eventually (gt_mem_nhds (half_pos ht)),
      Metric.tendsto_nhds.mp tail (t/2) (half_pos ht)] with k hk hu
    change dist (table P (blocks (w (f k)) (k+1)) i j) (Z i j) < t
    rw [LT.Quant.toPower]
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add ((late k i j).trans hk) hu).trans_eq (add_halves t))
  · intro k
    change supp (table P) (v k) r q
    rw [same]
    exact edge _

theorem matrixLeaktight_iff (sto : Stochastic P) :
    MatrixLeaktight (table P) ↔ RealLeaktight (table P) := by
  constructor
  · intro safe w h
    obtain ⟨v,hv⟩ := realLeak_to_matrix P sto h
    exact safe v hv
  · exact fun safe w h => safe w (matrixLeak_to_real P sto h)

end LT.LeakBridge

#check LT.LeakBridge.matrixLeaktight_iff
#print axioms LT.LeakBridge.matrixLeak_to_real
#print axioms LT.LeakBridge.realLeak_to_matrix
#print axioms LT.LeakBridge.matrixLeaktight_iff

/-! ## Public statements using the matrix-idempotent leak definition -/
namespace LT.Paper
open LT.Input LT.Sem LT.Closure LT.LeakBridge

variable {A Q : Type} [Fintype A] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : A → Matrix Q Q ℝ)

/-- Five criteria for the same finite stochastic transition table. -/
theorem criterion (sto : Stochastic P) (η : ℝ)
    (pos : 0 < η) (tiny : η < 1 / (2 * (Fintype.card Q : ℝ))) :
    (MatrixLeaktight (table P) ↔ RealMatrixApprox (table P)) ∧
    (MatrixLeaktight (table P) ↔ Bundle.SpectralGap (table P)) ∧
    (MatrixLeaktight (table P) ↔ ContinuousOmega (table P)) ∧
    (MatrixLeaktight (table P) ↔ Paths.DiagonalAt (table P) η) ∧
    (MatrixLeaktight (table P) ↔ Paths.DiagonalGrid (table P)) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  have bridge := matrixLeaktight_iff P sto
  exact ⟨bridge.trans (realMatrixIff s).symm,
    bridge.trans (Bundle.spectralIff s).symm,
    bridge.trans (Input.omegaIff P sto).symm,
    bridge.trans (Paths.diagonalIff P sto pos tiny).symm,
    bridge.trans (Paths.gridIff P sto).symm⟩

/-- The gap language contains the upper boundary and omits the lower one. -/
theorem separation (sto : Stochastic P) (safe : MatrixLeaktight (table P))
    (i : Q) (F : Q → Prop) (x y : ℝ) (hy : 0 < y) :
    RealSeparates (fun w => ∑ j, table P w i j * (indicator F).val j) x y :=
  Input.csl P sto ((matrixLeaktight_iff P sto).mp safe) i F x y hy

end LT.Paper

#check LT.Paper.criterion
#check LT.Paper.separation
#print axioms LT.Paper.criterion
#print axioms LT.Paper.separation

/-! ## A single scalar observation at a fixed accuracy -/
namespace LT.Paper
open LT.Input LT.Sem LT.LeakBridge
variable {A Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (P : A → Matrix Q Q ℝ)

/-- One finite readout with a uniform margin below half a unit of trace. -/
def TraceTest : Prop :=
  ∃ (M : Machine A) (g : M.Q → ℝ) (η : ℝ), η < 1/2 ∧
    ∀ w, |(∑ i, table P w i i) - g (M.run w)| ≤ η

theorem traceIff [Fintype A] (sto : Stochastic P) : MatrixLeaktight (table P) ↔ TraceTest P := by
  constructor
  · intro safe
    obtain ⟨_,⟨s⟩⟩ := supplies P sto
    have ap := (realMatrixIff s).mpr ((matrixLeaktight_iff P sto).mp safe)
    let d : ℝ := Fintype.card Q
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨M,g,hg⟩ := ap ((1/4)/d) (by positivity)
    refine ⟨M,fun q => ∑ i, g q i i,1/4,by norm_num,?_⟩
    intro w
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |table P w i i - g (M.run w) i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Q, ((1:ℝ)/4)/d := Finset.sum_le_sum fun i _ => (hg w i i).le
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change d * ((1/4)/d) = _
        field_simp
  · rintro ⟨M,g,η,tiny,bound⟩
    apply (matrixLeaktight_iff P sto).mpr
    by_contra bad
    obtain ⟨_,_,_,_,win⟩ := Paths.traceWindow P sto bad
    obtain ⟨u,v,same,h,_⟩ := win M ((1-2*η)/4) (by linarith)
    have x := (abs_le.mp (bound u)).2
    have y := (abs_le.mp (bound v)).1
    rw [same] at x
    linarith only [x,y,h,tiny]

/-- A single coarse scalar approximation characterizes arbitrary matrix accuracy. -/
theorem traceMatrixIff [Fintype A] (sto : Stochastic P) :
    TraceTest P ↔ RealMatrixApprox (table P) := by
  obtain ⟨_,⟨s⟩⟩ := supplies P sto
  exact (traceIff P sto).symm.trans ((matrixLeaktight_iff P sto).trans (realMatrixIff s).symm)

end LT.Paper

#check LT.Paper.traceIff
#check LT.Paper.traceMatrixIff
#print axioms LT.Paths.traceWindow
#print axioms LT.Paper.traceIff
#print axioms LT.Paper.traceMatrixIff

/-! ## Sharpness of the strict half-unit bound (Example 1.4) -/
namespace LT.TraceEndpoint
open LT.Input LT.Sem LT.LeakBridge LT.Graph LT.Lower Filter Topology
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def P : Bool → Mat
  | false => !![1/2,1/2,0; 0,1,0; 0,0,1]
  | true  => !![0,0,1; 1,0,0; 0,0,1]

theorem stochastic : Stochastic P := by
  constructor
  · intro a i j
    cases a <;> fin_cases i <;> fin_cases j <;> norm_num [P]
  · intro a i
    cases a <;> fin_cases i <;> norm_num [P,Fin.sum_univ_succ]

def observer : Machine Bool where
  Q := Bool
  states := [false,true]
  full := by intro q; cases q <;> simp
  init := false
  step := fun s a => s || a

def estimate (s : Bool) : ℝ := if s then 3/2 else 5/2

def plain (t : ℝ) : Mat := !![t,1-t,0; 0,1,0; 0,0,1]
def seen (p q t : ℝ) : Mat := !![p*t,p*(1-t),1-p; q*t,q*(1-t),1-q; 0,0,1]

private theorem grow (t : ℝ) : P false * plain t = plain (t/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,plain,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem start (t : ℝ) : P true * plain t = seen 0 1 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,plain,seen,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem mix (p q t : ℝ) : P false * seen p q t = seen ((p+q)/2) q t := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,seen,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem reset (p q t : ℝ) : P true * seen p q t = seen 0 p t := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,seen,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem eye : (1 : Mat) = plain 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [plain,Matrix.one_apply]

private theorem stays (w : List Bool) : w.foldl (fun s a => s || a) true = true := by
  induction w with
  | nil => rfl
  | cons a _ ih => simpa using ih

private theorem forms (w : List Bool) :
    (observer.run w = false ∧ ∃ t ∈ Set.Ioc (0:ℝ) 1, (w.map P).prod = plain t) ∨
    (observer.run w = true ∧ ∃ p ∈ Set.Ico (0:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1,
      ∃ t ∈ Set.Ioc (0:ℝ) 1, (w.map P).prod = seen p q t) := by
  have z : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have o : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  induction w with
  | nil => exact .inl ⟨rfl,1,⟨zero_lt_one,le_rfl⟩,eye⟩
  | cons a w ih =>
    have hb : observer.run (true :: w) = true := stays w
    simp only [List.map_cons,List.prod_cons]
    rcases ih with ⟨h,t,ht,r⟩ | ⟨h,p,hp,q,hq,t,ht,r⟩
    · rw [r]
      cases a
      · exact .inl ⟨h,t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,grow t⟩
      · exact .inr ⟨hb,0,z,1,o,t,ht,start t⟩
    · rw [r]
      cases a
      · exact .inr ⟨h,(p+q)/2,⟨by linarith [hp.1,hq.1],by linarith [hp.2,hq.2]⟩,
          q,hq,t,ht,mix p q t⟩
      · exact .inr ⟨hb,0,z,p,⟨hp.1,hp.2.le⟩,t,ht,reset p q t⟩

theorem half (w : List Bool) :
    |(∑ i, table P w i i) - estimate (observer.run w)| ≤ 1/2 := by
  unfold table
  rcases forms w with ⟨h,t,ht,r⟩ | ⟨h,p,hp,q,hq,t,ht,r⟩
  · rw [r,h]
    norm_num [plain,Fin.sum_univ_succ,estimate,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  · rw [r,h]
    norm_num [seen,Fin.sum_univ_succ,estimate,abs_le]
    have u := sub_nonneg.mpr ht.2
    constructor <;> linarith [mul_nonneg hp.1 ht.1.le,mul_nonneg hq.1 u,
      mul_le_mul_of_nonneg_right hp.2.le ht.1.le,mul_le_mul_of_nonneg_right hq.2 u]

open Classical in
/-- Knowing only the support suffices for a strict *pointwise* error bound. -/
def readSupport (E : Rel (Fin 3)) : ℝ :=
  if E 0 2 then (if E 0 0 ∨ E 1 1 then 3/2 else 1)
  else if E 0 1 then 5/2 else 3

theorem strictAt (w : List Bool) :
    |(∑ i, table P w i i) - readSupport (supp (table P) w)| < 1/2 := by
  unfold readSupport supp table
  rcases forms w with ⟨_,t,ht,r⟩ | ⟨_,p,hp,q,hq,t,ht,r⟩
  · rw [r]
    norm_num [plain,Fin.sum_univ_succ,abs_lt]
    split <;> constructor <;> linarith [ht.1,ht.2]
  · rw [r]
    have c := sub_pos.mpr hp.2
    have u := sub_nonneg.mpr ht.2
    have lo := mul_nonneg hp.1 ht.1.le
    have lo' := mul_nonneg hq.1 u
    have hi := mul_lt_mul_of_pos_right hp.2 ht.1
    have hi' := mul_le_mul_of_nonneg_right hq.2 u
    norm_num [seen,Fin.sum_univ_succ,abs_lt,c,hp.2]
    split
    · rename_i h
      rcases h with h | h <;> constructor <;> linarith
    · rename_i h
      push Not at h
      constructor <;> linarith [h.1,h.2]

def block (n : ℕ) : List Bool := List.replicate (n+1) false ++ [true]
def witness (n : ℕ) : List Bool := block n ++ block n
def residual (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
def stage (x : ℝ) : Mat := seen ((1-x)^2) (1-x) 1

private theorem product (n : ℕ) : ((witness n).map P).prod = stage (residual n) := by
  have pow (k : ℕ) : ((List.replicate k false).map P).prod = plain ((1/2:ℝ)^k) := by
    induction k with
    | zero => simpa using eye
    | succ k ih =>
      rw [List.replicate_succ,List.map_cons,List.prod_cons,ih,grow,pow_succ]
      congr 1
      ring
  simp only [witness,block,List.map_append,List.prod_append,pow,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,stage,residual,plain,seen,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem small (n : ℕ) : 0 < residual n ∧ residual n < 1 := by
  unfold residual
  exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)⟩

private def edges (i j : Fin 3) : Prop := j = 2 ∨ (i ≠ 2 ∧ j = 0)

private theorem graph (n : ℕ) : supp (table P) (witness n) = edges := by
  obtain ⟨a,b⟩ := small n
  have c := sub_pos.mpr b
  have e := pow_pos c 2
  have f : 0 < 1 - (1-residual n)^2 := by nlinarith
  funext i j
  unfold supp table
  rw [product]
  fin_cases i <;> fin_cases j <;> norm_num [stage,seen,edges,e,f,a,b]

theorem leak : MatrixLeak (table P) witness := by
  refine ⟨?_,stage 0,?_,?_,0,2,?_,?_,?_,?_⟩
  · intro n
    rw [graph]
    intro i j
    constructor
    · rintro (rfl | ⟨h,rfl⟩)
      · exact ⟨2,.inl rfl,.inl rfl⟩
      · exact ⟨0,.inr ⟨h,rfl⟩,.inr ⟨by decide,rfl⟩⟩
    · rintro ⟨k,h,g⟩
      rcases g with g | ⟨k2,g⟩
      · exact .inl g
      · exact .inr ⟨(Or.resolve_left h k2).1,g⟩
  · have lim : Tendsto residual atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have ct : Continuous (fun x : ℝ => stage x i j) := by
      fin_cases i <;> fin_cases j <;> simp [stage,seen] <;> fun_prop
    simp only [table,product]
    exact ct.continuousAt.tendsto.comp lim
  · change stage 0 * stage 0 = stage 0
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [stage,seen,Matrix.mul_apply,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [stage,seen]
  · intro j
    fin_cases j <;> norm_num [stage,seen]
  · norm_num [stage,seen]
  · intro n
    change supp (table P) (witness n) 0 2
    rw [graph]
    exact .inl rfl

/-- A two-state observer meets the weak inequality on a table with a leak. -/
theorem sharp : Stochastic P ∧ ¬ MatrixLeaktight (table P) ∧
    ∀ w, |(∑ i, table P w i i) - estimate (observer.run w)| ≤ 1/2 :=
  ⟨stochastic,fun safe => safe witness leak,half⟩

/-- Strict error for each word separately fails to give a uniform margin. -/
theorem pointwise :
    ¬ MatrixLeaktight (table P) ∧ ∃ (M : Machine Bool) (g : M.Q → ℝ),
      ∀ w, |(∑ i, table P w i i) - g (M.run w)| < 1/2 := by
  classical
  obtain ⟨_,⟨s⟩⟩ := supplies P stochastic
  let M : Machine Bool := ⟨Rel (Fin 3),Finset.univ.toList,by simp,supp (table P) [],
    fun E a => comp E (supp (table P) [a])⟩
  have run (w : List Bool) : M.run w = supp (table P) w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      change (w++[a]).foldl M.step M.init = _
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      change comp (M.run w) (supp (table P) [a]) = _
      rw [ih,LT.Poly.suppCat s]
  refine ⟨sharp.2.1,M,readSupport,?_⟩
  intro w
  rw [run]
  exact strictAt w

end LT.TraceEndpoint

#check LT.TraceEndpoint.sharp
#check LT.TraceEndpoint.pointwise
#print axioms LT.TraceEndpoint.sharp
#print axioms LT.TraceEndpoint.pointwise
