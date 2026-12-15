import Spec
import Limit

/-! This only reduces the conjecture to its actual moments.
    The moment theorem is not assumed in Spec and is not proved here. -/
open Filter
open scoped Topology
namespace LevSpec
universe u

noncomputable def fullPrefixMoment (G : Type u) [Fintype G] [AddCommGroup G]
    (k : ℕ) : ℝ := by
  classical
  letI := orderingFintype G
  exact LevLimit.uniformMoment (prefixSum G) k

def FullPrefixMomentClaim : Prop :=
  ∀ (A : ℕ → Type u) [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)],
    Tendsto (fun i => Fintype.card (A i)) atTop atTop →
    ∀ k : ℕ, Tendsto (fun i => fullPrefixMoment (A i) k) atTop
      (𝓝 (1 / (k.factorial : ℝ)))

theorem conjecture_of_actual_full_prefix_moments
    (hm : FullPrefixMomentClaim.{u}) : Conjecture.{u} := by
  intro A _ _ hcard
  classical
  letI : ∀ i, Fintype (Ordering (A i)) := fun i => orderingFintype (A i)
  letI : ∀ i, Nonempty (Ordering (A i)) :=
    fun i => ⟨(Fintype.equivFin (A i)).symm⟩
  have hl := LevLimit.mean_limit (l := atTop) (fun i => prefixSum (A i))
    (by simpa only [fullPrefixMoment] using hm A hcard)
  simpa only [meanFraction, range] using hl

#print axioms conjecture_of_actual_full_prefix_moments
end LevSpec
