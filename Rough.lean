import Gaps

namespace LevAtoms
open Finset
variable {n k : ℕ}

def allBlocks (f : Fin (k+1) → Fin n) : Fin (k+1) → Finset (Fin n) :=
  Fin.cons (rest f) (gap f)

theorem all_nonempty (f : Fin (k+1) → Fin n) (hf : StrictMono f) (i : Fin (k+1)) :
    (allBlocks f i).Nonempty := by
  cases i using Fin.cases with
  | zero =>
    simpa only [allBlocks, Fin.cons_zero] using
      (card_pos.mp <| (Nat.succ_pos _).trans_le (rest_card f hf))
  | succ i => simpa only [allBlocks, Fin.cons_succ] using gap_nonempty f hf i

theorem all_disjoint (f : Fin (k+1) → Fin n) (hf : StrictMono f) :
    Pairwise fun i j => Disjoint (allBlocks f i) (allBlocks f j) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => simpa [allBlocks] using rest_disjoint f j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa [allBlocks] using (rest_disjoint f i).symm
    | succ j =>
      simpa [allBlocks] using gap_disjoint f hf (show i ≠ j from fun h => hij (congrArg _ h))

theorem all_cover (f : Fin (k+1) → Fin n) :
    univ.biUnion (allBlocks f) = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x ∈ univ.biUnion (gap f)
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i.succ,mem_univ _,by simpa [allBlocks] using hi⟩
  · exact mem_biUnion.mpr ⟨0,mem_univ _,by simpa [allBlocks, rest] using h⟩

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- Unconditional pointwise upper bound for the actual collision event,
including tuples containing the final time. -/
theorem rough_collision (f : Fin (k+1) → Fin (Fintype.card G)) (hf : StrictMono f) :
    (univ.filter (fun a : LevSpec.Ordering G => ∃ y, ∀ i, LevSpec.prefixSum G a (f i) = y)).card *
      Fintype.card G ^ k ≤ Fintype.card (LevSpec.Ordering G) * (k+1)^k := by
  let target : Fin (k+1) → G := Fin.cons (∑ x : G, x) (fun _ => 0)
  have h := largest_bound (allBlocks f) target
    (all_nonempty f hf) (all_disjoint f hf) (all_cover f)
  rw [Fintype.card_fin] at h
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) h
  intro a ha
  have hg := (collision_iff f hf a).mp (mem_filter.mp ha).2
  simp only [mem_filter, mem_univ, true_and]
  intro i
  cases i using Fin.cases with
  | zero => simpa [allBlocks, target] using sum_rest f hf a hg
  | succ i => simpa [allBlocks, target] using hg i

#print axioms all_nonempty
#print axioms all_disjoint
#print axioms all_cover
#print axioms rough_collision
end LevAtoms
