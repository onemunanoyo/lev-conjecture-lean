import Spec
import Collision
import Mathlib.Data.Finset.Sort

open Finset
namespace LevSpec
universe u
variable (G : Type u) [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- The finite set of all orderings is independent of the choice of instance. -/
theorem ordering_instance_independent (i j : Fintype (Ordering G)) : i = j :=
  Subsingleton.elim _ _

theorem collision_count_sorted {k : ℕ} (s : Finset (Fin (Fintype.card G))) (hs : s.card = k) :
    LevLimit.collisions (prefixSum G) s =
      (univ.filter (fun π : Ordering G => ∃ y, ∀ i : Fin k,
        prefixSum G π (s.orderEmbOfFin hs i) = y)).card := by
  unfold LevLimit.collisions
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, fun i => hy _ (s.orderEmbOfFin_mem hs i)⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, fun t ht => ?_⟩
    have hr : t ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [s.range_orderEmbOfFin hs]
      exact ht
    obtain ⟨i, rfl⟩ := hr
    exact hy i

#print axioms collision_count_sorted
end LevSpec
