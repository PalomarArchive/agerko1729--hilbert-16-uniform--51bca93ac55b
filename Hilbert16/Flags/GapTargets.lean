module

public import Hilbert16.Flags.CentreGap
public import Hilbert16.Flags.PartDiscs

@[expose] public section

/-! The flank bounds hold on overlaps and persist
throughout the Taylor-sized transverse search discs. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer Expansion
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p q ε : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {Q : β → Gaussian.Request ι d}
  {i : Fin (n+1)} {U : Tree n (ι → ℂ) (n+1)} {J K : Set (ι → ℂ)} {k : ℕ}

def overlap (P : L.TargetFamily m B (Y := ι → ℂ)) (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :=
  P.part A p i δ ⊓ P.part A p (prev i) δ

lemma Tested.on_overlap (T : P.Tested bg J K k A q p) (hi : i ≠ 0)
    {R : β × ℂ → Prop} (hr : ∀ᶠ x in T.family.flank i k,R x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in P.overlap A p i δ,R (P.select x) := by
  obtain ⟨ε,he,hr⟩ := hr
  filter_upwards [TestPath.small_parameters he,TestPath.small_parameters one_pos] with δ he hd
  let S := T.family
  have ha := ((T.part i hd).mono_left (show P.overlap A p i δ ≤ P.part A p i δ from inf_le_left)).mono_right (S.active_zone i δ k)
  have hb := (T.part (prev i) hd).mono_left (show P.overlap A p i δ ≤ P.part A p (prev i) δ from inf_le_right)
  filter_upwards [ha.eventually hr,ha.eventually (S.here _ _),hb.eventually (S.here _ _)] with x hr h₁ h₂
  apply hr
  refine lt_of_lt_of_le (lt_of_not_ge fun h => ?_) he.2
  exact h₂.1.2 i (prev_lt hi) (((S.D x).core_iff hd).mpr ⟨(S.D x).zone_sector i h₁.1,h⟩)

variable [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
  (hG : L.FlankGaps bg (lift y) U A) (hi : i ≠ 0)
include h ht hg hs hM hA hp hG hi

theorem TargetJets.overlap_gaps :
    ∃ c > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate (P.overlap A p i δ) (height i ∘ P.point) (U.centerGap i ∘ P.point) c := by
  rcases m.eq_or_neBot with hb|hb
  · refine ⟨1,one_pos,Eventually.of_forall fun _ => ⟨0,?_⟩⟩
    simp [overlap,part,hb]
  obtain ⟨J,hj,s,hh⟩ := hG
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA hj s hp
  obtain ⟨c,hc,C,hd⟩ := hh T.family T.inputs i
  refine ⟨c,hc,?_⟩
  filter_upwards [T.on_overlap hi hd] with δ hd
  refine ⟨C,?_⟩
  filter_upwards [hd,T.same_point.filter_mono (inf_le_left.trans part_le)] with x hx he
  simp only [comp_apply,← he];exact hx

variable (w : ι → ℂ) (hd : p ≤ (d:ℝ))
local notation "r" => P.discSize (d+3)
local notation "Z" => (fun x : β × ℂ => L.trialPoint bg w (P.point (Prod.fst x)) (Prod.snd x))
include hd

theorem TargetJets.overlap_trials :
    ∃ c > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate (discs (P.overlap A p i δ) r) (height i ∘ Z) (U.centerGap i ∘ Z) c := by
  have he : ∀ᶠ x in m,r x ≤ 1*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h,one_mul];exact le_rfl
  obtain ⟨c,hc,hh⟩ := (h.sweep w he).overlap_gaps (ht.sweep w he) hg hs hM hA
    (hp.trans (lt_add_one p).le) hG hi
  obtain ⟨ε,hε,C,hC⟩ := ((TestPath.small_parameters one_pos).and hh).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ
  have hu (j : Fin (n+1)) := h.part_discs (i:=j) (A:=A) ht hg hs w he (by linarith [hM.large]) hp (lt_add_one p) hd
    hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have H : discs (P.overlap A p i δ) r ≤ (P.sweep bg w r).overlap A (p+1) i ε :=
    le_inf ((discs.mono_base inf_le_left).trans (hu i)) ((discs.mono_base inf_le_right).trans (hu _))
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono H,(h.sweep_point w he).filter_mono (H.trans (inf_le_left.trans part_le))]
    with x hx hz
  simp only [comp_apply,hz] at hx;exact hx

end Hilbert16.Flags.Layout.TargetFamily


