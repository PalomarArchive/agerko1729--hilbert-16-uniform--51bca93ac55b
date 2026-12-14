module

public import Hilbert16.Flags.FrozenRows
public import Hilbert16.Flags.Freezing.Since
public import Hilbert16.Flags.Freezing.Price

@[expose] public section

/-! Transfer moving test bounds to independent target jets. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)

variable {L bg J i F S}

variable {bb : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {E : Tree n (ι → ℂ) (n+1)}
  {J' : Set (ι → ℂ)} [l.NeBot]

lemma FreezingTestSince.rowFreezes {k : ℕ} {A M : ℝ} {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
    (hh : L.FreezingTestSince k bb J' i F S A) (hj : J' ∈ 𝓝 (lift y))
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) : L.RowFreezes bb y A i F S := by
  intro β m d B C p P Q hP ht hp
  rcases m.eq_or_neBot with hm|hm
  · exact Eventually.of_forall fun _ _ => ⟨1,one_pos,0,by simp [TargetFamily.part,hm]⟩
  obtain ⟨_,U,_⟩ := hP.fixedTest ht hg hs hM hA hj k hp
  filter_upwards [hh U.family U.inputs,TestPath.small_parameters one_pos] with δ hh hδ N
  obtain ⟨r,hr,K,hK⟩ := hh N
  refine ⟨r,hr,K,?_⟩
  filter_upwards [(U.part i hδ).eventually hK,U.same_point.filter_mono inf_le_left] with x hx he
  simp only [comp_apply] at he
  rwa [he] at hx

theorem FreezingTree.frozenRows (h : L.FreezingTree bb J' E le_rfl) (hj : J' ∈ 𝓝 (lift y))
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w)) :
    L.FrozenRows bb y E := by
  intro i v hv
  obtain ⟨S,_,hh⟩ := h.row (i := i) v (by omega)
  obtain ⟨M,hM⟩ := L.exists_fixed
  refine ⟨S,?_⟩
  filter_upwards [hh,eventually_ge_atTop M] with A hh hA
  exact FreezingTestSince.rowFreezes (k := 0) hh hj hg hs hM hA

theorem FreezingSinceTree.all_rows {k : ℕ} {M a : ℝ} (h : L.FreezingSinceTree k a bb J' E le_rfl)
    (hj : J' ∈ 𝓝 (lift y)) (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w)) (hM : L.Fixed M) :
    ∀ i : Fin (n+1),∀ v : List ℝ,v.length+i.val = n →
      ∃ S,S.Stationary ∧ ∀ A ≥ max a M,L.RowFreezes bb y A i (E.rows v) S := by
  intro i v hv
  obtain ⟨S,ht,hh⟩ := h.row (i := i) v (by omega)
  exact ⟨S,ht,fun A ha => FreezingTestSince.rowFreezes (hh _ ((le_max_left _ _).trans ha)) hj hg hs hM ((le_max_right _ _).trans ha)⟩

theorem FreezingSinceTree.frozenRows {k : ℕ} {a : ℝ} (h : L.FreezingSinceTree k a bb J' E le_rfl)
    (hj : J' ∈ 𝓝 (lift y)) (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w)) :
    L.FrozenRows bb y E := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  intro i v hv
  obtain ⟨S,_,hh⟩ := h.all_rows hj hg hs hM i v hv
  exact ⟨S,(eventually_ge_atTop _).mono hh⟩

variable {d : ℕ} {M A B C p e r : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {Q : β → Gaussian.Request ι d}

theorem TargetFamily.TargetJets.compensated_cost (h : P.TargetJets bb Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (he : e ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (i : Fin (n+1)) (K : ℝ) :
    ∀ᶠ x in P.part A p i e,L.Compensation i (P.point x) r K := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have hc := (U.family.compensation U.line i 0 hr K).filter_mono (U.family.active_zone i e 0)
  filter_upwards [(U.part i he).eventually hc,U.same_point.filter_mono inf_le_left] with x hx hu
  simp only [comp_apply] at hu
  rwa [hu] at hx

theorem TargetFamily.TargetJets.priced_cost (h : P.TargetJets bb Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (he : e ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (i : Fin (n+1)) (K : ℝ) :
    ∀ᶠ x in P.part A p i e,L.Compensation i (P.point x) r (jetPrice i (P.point x) (P.place x) K) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have hc := U.family.priced (i := i) U.line he 0 hr K
  filter_upwards [(U.part i he).eventually hc,U.same_point.filter_mono inf_le_left] with x hx hu
  simp only [comp_apply] at hu
  rwa [hu] at hx

theorem TargetFamily.TargetJets.part_sizes (h : P.TargetJets bb Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (he : e ∈ Ioc (0:ℝ) 1) (i : Fin (n+1)) :
    Tendsto (fun x => ((P.point x).1 i).re) (P.part A p i e) atTop ∧
    ∀ j ≤ i, ∀ᶠ x in P.part A p i e, ‖(P.point x).1 j‖ ≤ Real.exp ((1+1/A)*(1+((P.point x).1 i).re)) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  let T := U.family
  have hpos : 0 < A := by linarith [hM.large]
  have hpart := (U.part i he).mono_right (T.active_zone i e 0)
  have hsame := U.same_point.filter_mono (show P.part A p i e ≤ m from inf_le_left)
  refine ⟨tendsto_atTop.mpr fun c => ?_,fun j hj => ?_⟩
  · filter_upwards [hpart.eventually ((T.re_large i 0).eventually_ge_atTop c),hsame] with x hx hu
    rw [← hu];exact hx
  filter_upwards [hpart.eventually (T.re_buffer hpos hj 0),hsame,
    hpart.eventually ((T.log_small j 0 one_pos).filter_mono (T.zone_le hj 0))] with x hx hu hv
  rw [← hu]
  change ‖Complex.exp (T.logScale j (P.select x))‖ ≤ Real.exp ((1+1/A)*(1+T.re i (P.select x)))
  rw [Complex.norm_exp,Real.exp_le_exp]
  rw [one_mul] at hv
  exact (hv.trans ((le_abs_self _).trans hx)).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity))

end Hilbert16.Flags.Layout
