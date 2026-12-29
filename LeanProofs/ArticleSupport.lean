import Mathlib

/-! Basic facts used in the proofs of the article. -/
open Set Filter Topology

namespace LeanProofs.ArticleSupport

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Pseudocompactness in its continuous-real-function formulation. -/
def IsPseudocompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ M : ℝ, ∀ x, |f x| ≤ M

theorem not_locallyFinite_of_pseudocompact [CompletelyRegularSpace X]
    (hX : IsPseudocompact X) {V : ℕ → Set X}
    (hV : ∀ n, IsOpen (V n)) (hne : ∀ n, (V n).Nonempty) : ¬ LocallyFinite V := by
  classical
  intro hlf
  choose x hx using hne
  have sep := fun n => CompletelyRegularSpace.completely_regular_isOpen
    (x n) (V n) (hV n) (hx n)
  choose f hfc hfx hfout using sep
  let g : ℕ → X → ℝ := fun n y => (n : ℝ) * (1 - (f n y : ℝ))
  have hgc : ∀ n, Continuous (g n) := by
    intro n
    exact continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp (hfc n)))
  have hgpos : ∀ n y, 0 ≤ g n y := by
    intro n y
    exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (f n y).property.2)
  have hgsupp : ∀ n, Function.support (g n) ⊆ V n := by
    intro n y hy
    by_contra hyV
    have he := hfout n hyV
    apply hy
    simp [g, he]
  have hglf : LocallyFinite (fun n => Function.support (g n)) := hlf.subset hgsupp
  obtain ⟨M, hM⟩ := hX (fun y => ∑ᶠ n, g n y) (continuous_finsum hgc hglf)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hval : g n (x n) = (n : ℝ) := by simp [g, hfx n]
  have hle : g n (x n) ≤ ∑ᶠ k, g k (x n) :=
    single_le_finsum n (hglf.point_finite (x n)) (fun k => hgpos k (x n))
  have hbound := (le_abs_self (∑ᶠ k, g k (x n))).trans (hM (x n))
  rw [hval] at hle
  exact (not_le_of_gt hn) (hle.trans hbound)

theorem small_fibers_of_failed_intersection {S : Type u} (U : Ultrafilter S)
    {A : Set (Set S)} (hA : ∀ t ∈ A, t ∈ U) (hAn : ⋂₀ A ∉ U) :
    ∃ r : S → A, ∀ t : A, {s | r s = t} ∉ U := by
  classical
  have hne : A.Nonempty := by
    by_contra h
    have he : A = ∅ := not_nonempty_iff_eq_empty.mp h
    exact hAn (by rw [he, sInter_empty]; exact Filter.univ_mem)
  let d : A := ⟨hne.choose, hne.choose_spec⟩
  let r : S → A := fun s => if hs : ∃ t : A, s ∉ t.val then hs.choose else d
  refine ⟨r, ?_⟩
  intro t ht
  have hnot : (⋂₀ A)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hAn
  obtain ⟨s, ⟨hsr, hst⟩, hsA⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem ht (hA t.val t.property)) hnot)
  have hex : ∃ z : A, s ∉ z.val := by
    by_contra! h
    exact hsA (mem_sInter.mpr (fun z hz => h ⟨z, hz⟩))
  have hr : s ∉ (r s).val := by
    dsimp [r]
    rw [dif_pos hex]
    exact hex.choose_spec
  exact hr (hsr.symm ▸ hst)

lemma open_inter_closure_subset {U A : Set X} (hU : IsOpen U) :
    U ∩ closure A ⊆ closure (U ∩ A) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro V hV hxV
  obtain ⟨y, hy, hyA⟩ := mem_closure_iff.mp hx.2 (V ∩ U) (hV.inter hU) ⟨hxV, hx.1⟩
  exact ⟨y, hy.1, hy.2, hyA⟩

lemma exists_open_nonempty_closure_subset [RegularSpace X]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, ⟨hxV, hV⟩, hVU⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hx)
  exact ⟨V, hV, ⟨x, hxV⟩, hVU⟩

lemma pseudocompact_of_no_locallyFinite
    (hLF : ∀ V : ℕ → Set X, (∀ n, IsOpen (V n)) →
      (∀ n, (V n).Nonempty) → ¬ LocallyFinite V) : IsPseudocompact X := by
  classical
  intro f hf
  by_contra! h
  let V : ℕ → Set X := fun n => {x | (n : ℝ) < |f x|}
  have hV : ∀ n, IsOpen (V n) := fun n => isOpen_lt continuous_const hf.abs
  have hn : ∀ n, (V n).Nonempty := fun n => h (n : ℝ)
  apply hLF V hV hn
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt |f x|
  let O := {y | |f y| < (N : ℝ)}
  refine ⟨O, (isOpen_lt hf.abs continuous_const).mem_nhds hN, ?_⟩
  apply (Set.finite_Iio N).subset
  intro n hn
  obtain ⟨y, hyn, hyN⟩ := hn
  change n < N
  have hh : (n : ℝ) < (N : ℝ) := lt_trans hyn hyN
  exact_mod_cast hh

end LeanProofs.ArticleSupport
