module

public import Hilbert16.Flags.Segment.Master
public import Hilbert16.Flags.Sampling
public import Hilbert16.Flags.Zone.Tiny

@[expose] public section

/-! Compare the restored phases with the geometric phases on
the whole zone. At the free first scale equality is exact. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

theorem Origin.trial (h : T.Origin i P) (hd : 2 ≤ d) (hk : U ≤ (k:ℝ))
    (hp : P.Sampling bg y d) (hx : X.Sampling bg y d)
    (hs : P.Shift X k) (hg : X.point =ᶠ[ℛ] g) : T.MasterTrial y bg i g := by
  obtain ⟨_,_,ht,hq⟩ := hp
  obtain ⟨_,_,hr,hz⟩ := hx
  exact ⟨P,X,h,⟨_,_,_,hq,ht⟩,⟨_,_,_,hd,hz,hr⟩,⟨_,hk,hs⟩,hg⟩

def Tracks (T : L.Moving m A B U p drift) (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) :=
  ∀ j ≤ i,Tendsto (coord j ∘ g - T.Z j) (T.points 0 (T.zone i)) (𝓝 0)

omit [Fintype ι] in
lemma Origin.coordinate (h : T.Origin i P) (j : Fin (n+1)) : coord j ∘ P.point =ᶠ[ℛ] T.Z j := by
  filter_upwards [h] with x hx
  change Complex.exp (L.path (P.anchor x) (P.background x) j (P.place x)) = _
  rw [hx.1,hx.2.1,hx.2.2]
  rfl

omit [Fintype ι] in
theorem Origin.tracks (h : T.Origin i P) (hg : X.point =ᶠ[ℛ] g)
    (he : X.TinyMove P ℛ i ∧ X.CoordinateBudget ℛ i) : T.Tracks i g := by
  intro j hj
  have hv := (he.1.lower he.2 hj).tendsto (he.2.large i le_rfl)
  have hn := hv.neg
  rw [neg_zero] at hn
  refine hn.congr' ?_
  filter_upwards [h.coordinate j,hg] with x hh hx
  rw [neg_sub,hx,Pi.sub_apply,←hh]
  rfl

theorem MasterTrial.tracks_zero (h : T.MasterTrial y bg 0 g) : T.Tracks 0 g := by
  obtain ⟨P,X,hP,_,_,⟨_,_,hh⟩,hx⟩ := h
  intro j hj
  have hu : ¬L.dep j := fun hu => (Fin.zero_le _).not_gt ((L.child_lt hu).trans_le hj)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hP.coordinate j,hx] with x he ht
  simp only [Pi.sub_apply,comp_apply,← ht,← he,coord,TargetFamily.point]
  rw [hh.anchor,hh.place,L.free_path_independent _ (X.background x) (P.background x) _ hu,sub_self]

end Hilbert16.Flags.Layout.Moving
