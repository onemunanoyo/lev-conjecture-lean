import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite atom bound for prescribed sums on blocks of a random ordering.
No independence of different blocks is assumed. -/
namespace LevAtoms
open Finset
variable {I K G : Type*} [Fintype I] [Fintype K] [Fintype G]
  [DecidableEq I] [DecidableEq G]

/-- Move the pivots to any given injection into the hidden slots,
without disturbing the visible slots. -/
theorem move (H : Finset I) (p e : K ↪ ↥H) :
    ∃ σ : Equiv.Perm I, (∀ i, σ (p i) = (e i).val) ∧ (∀ x ∉ H, σ x = x) := by
  classical
  let f := p.toEquivRange.symm.trans e.toEquivRange
  let s := f.extendSubtype
  refine ⟨Equiv.Perm.ofSubtype (p := fun x => x ∈ H) s, ?_, ?_⟩
  · intro i
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (p i).property]
    have h : s (p i) = e i := by
      change f.extendSubtype (p i) = e i
      rw [Equiv.extendSubtype_apply_of_mem f _ (Set.mem_range_self i)]
      change (e.toEquivRange (p.toEquivRange.symm (p.toEquivRange i))).val = e i
      rw [Equiv.symm_apply_apply]
      rfl
    exact congrArg Subtype.val h
  · intro x hx
    exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

/-- If visible slots determine the k pivot values on a family of orderings,
each ordering in the family encodes (|H|)_k distinct orderings, and all
these images are disjoint, even across different visible data. -/
theorem forced_bound (H : Finset I) (p : K ↪ ↥H) (good : Finset (I ≃ G))
    (force : ∀ a ∈ good, ∀ b ∈ good, (∀ x ∉ H, a x = b x) →
        ∀ i, a (p i) = b (p i)) :
    good.card * H.card.descFactorial (Fintype.card K) ≤ Fintype.card (I ≃ G) := by
  classical
  choose σ hp hfixed using move H p
  let encode : (↥good × (K ↪ ↥H)) → (I ≃ G) :=
    fun z => (σ z.2).symm.trans z.1.val
  have inj : Function.Injective encode := by
    rintro ⟨a,e⟩ ⟨b,f⟩ h
    change (σ e).symm.trans a.val = (σ f).symm.trans b.val at h
    have vis : ∀ x ∉ H, a.val x = b.val x := by
      intro x hx
      have he : (σ e).symm x = x := (Equiv.symm_apply_eq _).mpr (hfixed e x hx).symm
      have hf : (σ f).symm x = x := (Equiv.symm_apply_eq _).mpr (hfixed f x hx).symm
      simpa only [Equiv.trans_apply, he, hf] using DFunLike.congr_fun h x
    have piv := force _ a.property _ b.property vis
    have ef : e = f := by
      apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      apply ((σ e).symm.trans a.val).injective
      calc
        _ = a.val (p i) := by rw [← hp e i, Equiv.trans_apply, Equiv.symm_apply_apply]
        _ = b.val (p i) := piv i
        _ = _ := by rw [h, ← hp f i, Equiv.trans_apply, Equiv.symm_apply_apply]
    subst f
    have ab : a = b := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
        DFunLike.congr_fun h (σ e x)
    rw [ab]
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_embedding_eq] using
    Fintype.card_le_of_injective encode inj

variable [AddCommGroup G]

/-- Prescribe one sum per block. Each block contains exactly one hidden pivot.
The remaining |H|-k slots can all lie in the largest (omitted) block. -/
theorem block_bound (H : Finset I) (p : K ↪ ↥H) (B : K → Finset I) (target : K → G)
    (hp : ∀ i, (p i).val ∈ B i)
    (hidden : ∀ i x, x ∈ B i → x ∈ H → x = (p i).val) :
    (univ.filter (fun a : I ≃ G => ∀ i, ∑ x ∈ B i, a x = target i)).card *
      H.card.descFactorial (Fintype.card K) ≤ Fintype.card (I ≃ G) := by
  apply forced_bound H p
  intro a ha b hb vis i
  have heq := ((mem_filter.mp ha).2 i).trans ((mem_filter.mp hb).2 i).symm
  have hsum : ∑ x ∈ (B i).erase (p i).val, a x = ∑ x ∈ (B i).erase (p i).val, b x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨hne,hmem⟩ := mem_erase.mp hx
    exact vis x fun hxH => hne (hidden i x hmem hxH)
  rw [← add_sum_erase _ _ (hp i), ← add_sum_erase _ (fun x => b x) (hp i), hsum] at heq
  exact add_right_cancel heq

/-- A uniform bound for all nonempty disjoint blocks, with no size or ordering
hypothesis. Choose a reserve R (e.g. the longest omitted block). -/
theorem reserve_bound (R : Finset I) (B : K → Finset I) (target : K → G)
    (hne : ∀ i, (B i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hr : ∀ i, Disjoint R (B i)) :
    (univ.filter (fun a : I ≃ G => ∀ i, ∑ x ∈ B i, a x = target i)).card *
      (R.card + Fintype.card K).descFactorial (Fintype.card K) ≤ Fintype.card (I ≃ G) := by
  classical
  choose q hq using hne
  have inj : Function.Injective q := by
    intro i j h
    by_contra hij
    exact disjoint_left.mp (hd hij) (hq i) (h.symm ▸ hq j)
  let H := R ∪ univ.image q
  have d : Disjoint R (univ.image q) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
    exact disjoint_left.mp (hr i) hx (hq i)
  have card : H.card = R.card + Fintype.card K := by
    unfold H; rw [card_union_of_disjoint d, card_image_of_injective _ inj, card_univ]
  let p : K ↪ ↥H := ⟨fun i => ⟨q i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩,
    fun _ _ h => inj (congrArg Subtype.val h)⟩
  rw [← card]
  apply block_bound H p B target hq
  intro i x hx hxH
  rcases mem_union.mp hxH with h | h
  · exact (disjoint_left.mp (hr i) h hx).elim
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    by_cases hji : j = i
    · subst j; rfl
    · exact (disjoint_left.mp (hd hji) (hq j) hx).elim

#print axioms move
#print axioms forced_bound
#print axioms block_bound
#print axioms reserve_bound
end LevAtoms
