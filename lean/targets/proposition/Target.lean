import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.SetTheory.Cardinal.Order

open scoped Pointwise

universe u

/-- The zeroth iterate is A. Each successor takes the left difference set. -/
def HooshmandG2.iter {G : Type u} [Group G] (A : Set G) (n : ℕ) : Set G :=
  Nat.rec A (fun _ D => D⁻¹ * D) n

/-- The union of the strictly positive left difference iterates. -/
def HooshmandG2.positiveUnion {G : Type u} [Group G] (A : Set G) : Set G :=
  {g | ∃ n : ℕ, 0 < n ∧ g ∈ HooshmandG2.iter A n}

/-- Multiplication on A × B has unique representations. -/
def HooshmandG2.direct {G : Type u} [Group G] (A B : Set G) : Prop :=
  Function.Injective (fun p : A × B => (p.1 : G) * (p.2 : G))

/-- A right subfactor is inclusion-maximal among subsets with direct product. -/
def HooshmandG2.rightSubfactor {G : Type u} [Group G] (A B : Set G) : Prop :=
  HooshmandG2.direct A B ∧ ∀ C : Set G, B ⊆ C → HooshmandG2.direct A C → C ⊆ B

/-- The cardinalities of all right subfactors of A. -/
def HooshmandG2.spectrum {G : Type u} [Group G] (A : Set G) : Set Cardinal.{u} :=
  {c | ∃ B : Set G, HooshmandG2.rightSubfactor A B ∧ Cardinal.mk B = c}

/-- Hooshmand, arXiv:2604.08724v1, §1.4(g2), forward implication. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [Group G] [Countable G] [Infinite G] (A : Set G),
    A.Nonempty → HooshmandG2.positiveUnion A = Set.univ →
    (∀ n : ℕ, HooshmandG2.iter A n ≠ HooshmandG2.iter A (n + 1)) →
    sSup (HooshmandG2.spectrum A) = Cardinal.aleph0 ∧
    sInf (HooshmandG2.spectrum A) = Cardinal.aleph0
