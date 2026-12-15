import Largest
import Mathlib.Algebra.BigOperators.Fin

namespace LevAtoms
open Finset
attribute [local instance high] Fintype.decidableForallFintype

variable {n k : ℕ}

/-- The i-th interval of positions, left closed, right open. -/
def block (n : ℕ) (t : Fin (k+2) → ℕ) (i : Fin (k+1)) : Finset (Fin n) :=
  univ.filter fun x => t i.castSucc ≤ x.val ∧ x.val < t i.succ

theorem mem_block (t : Fin (k+2) → ℕ) (i : Fin (k+1)) (x : Fin n) :
    x ∈ block n t i ↔ t i.castSucc ≤ x.val ∧ x.val < t i.succ := by simp [block]

theorem block_nonempty (t : Fin (k+2) → ℕ) (ht : StrictMono t)
    (hend : t (Fin.last (k+1)) = n) (i : Fin (k+1)) : (block n t i).Nonempty := by
  have h := ht (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have h' := ht.monotone (Fin.le_last i.succ)
  rw [hend] at h'
  exact ⟨⟨_, h.trans_le h'⟩,(mem_block _ _ _).mpr ⟨le_rfl,h⟩⟩

theorem block_disjoint (n : ℕ) (t : Fin (k+2) → ℕ) (ht : StrictMono t) :
    Pairwise fun i j => Disjoint (block n t i) (block n t j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hi,hi'⟩ := (mem_block _ _ _).mp hx
  obtain ⟨hj,hj'⟩ := (mem_block _ _ _).mp hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact hi'.not_ge ((ht.monotone (show i.succ ≤ j.castSucc from h)).trans hj)
  · exact hj'.not_ge ((ht.monotone (show j.succ ≤ i.castSucc from h)).trans hi)

theorem block_cover (t : Fin (k+2) → ℕ)
    (h0 : t 0 = 0) (hend : t (Fin.last (k+1)) = n) :
    univ.biUnion (block n t) = univ := by
  apply eq_univ_of_forall
  intro x
  let S := univ.filter fun j => x.val < t j
  have hS : S.Nonempty := ⟨Fin.last (k+1),mem_filter.mpr ⟨mem_univ _, by rw [hend]; exact x.isLt⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image S Fin.val hS
  have h := (mem_filter.mp hj).2
  cases j using Fin.cases with
  | zero => rw [h0] at h; omega
  | succ i =>
    refine mem_biUnion.mpr ⟨i,mem_univ _,(mem_block _ _ _).mpr ⟨?_,h⟩⟩
    by_contra! hn
    have := hm i.castSucc (mem_filter.mpr ⟨mem_univ _, hn⟩)
    exact Nat.not_succ_le_self i.val this

variable {G : Type*} [AddCommGroup G]

def pref (a : Fin n → G) (m : ℕ) : G := ((List.ofFn a).take m).sum

theorem sum_block (t : Fin (k+2) → ℕ) (ht : StrictMono t)
    (a : Fin n → G) (i : Fin (k+1)) :
    ∑ x ∈ block n t i, a x = pref a (t i.succ) - pref a (t i.castSucc) := by
  unfold pref
  rw [List.sum_take_ofFn, List.sum_take_ofFn, eq_sub_iff_add_eq]
  have h := ht (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hd : Disjoint (block n t i) (univ.filter fun x : Fin n => x.val < t i.castSucc) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact ((mem_filter.mp hx').2).not_ge ((mem_block _ _ _).mp hx).1
  rw [← sum_union hd]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_union, mem_block, mem_filter, mem_univ, true_and]
  omega

/-- Exact conversion, not just one implication. -/
theorem prefix_iff (t : Fin (k+2) → ℕ) (ht : StrictMono t) (h0 : t 0 = 0)
    (a : Fin n → G) (y : Fin (k+2) → G) (hy0 : y 0 = 0) :
    (∀ j, pref a (t j) = y j) ↔
      (∀ i, ∑ x ∈ block n t i, a x = y i.succ - y i.castSucc) := by
  constructor
  · intro h i
    rw [sum_block _ ht, h, h]
  · intro h j
    induction j using Fin.induction with
    | zero => simp [pref, h0, hy0]
    | succ i ih =>
      have hh := h i
      rw [sum_block _ ht, ih] at hh
      exact sub_left_inj.mp hh

#print axioms block_nonempty
#print axioms block_disjoint
#print axioms block_cover
#print axioms sum_block
#print axioms prefix_iff
end LevAtoms
