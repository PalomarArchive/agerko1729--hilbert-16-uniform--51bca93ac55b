module

public import Hilbert16.Flags.Segment.Origin
public import Hilbert16.Flags.Segment.Threshold
public import Hilbert16.Flags.Differentiate.Frozen
public import Hilbert16.Flags.Zone.Budget

@[expose] public section

/-! The master and the actual input need only attain receding
targets on the current zone. A high-order change of background
preserves the collar and reaches a slightly weaker buffer. -/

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

def MasterTrial (T : L.Moving m A B U p drift) (y : ι→ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) :=
  ∃ P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ), T.Origin i P ∧
    (∃ (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),P.TargetJets bg R ∧
      Gaussian.Request.Receding R y C (T.points 0 (T.zone i))) ∧
    (∃ (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),2 ≤ d ∧ X.TargetJets bg R ∧
      Gaussian.Request.Receding R y C (T.points 0 (T.zone i))) ∧
    (∃ k : ℕ,U ≤ (k:ℝ) ∧ P.Shift X k) ∧ X.point =ᶠ[T.points 0 (T.zone i)] g

attribute [local irreducible] sampleBorder
variable [l.NeBot] {g : β × ℂ → Point n (ι→ℂ)}
    (hc : L.FreezeContext M y bg) (hp : 2 ≤ U)

include hc hp in
theorem MasterTrial.narrow [m.NeBot] (h : T.MasterTrial y bg i g) :
    Tendsto g (T.narrow i 0) (L.sampleBorder y bg i false) := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨_,_,_,_,hR,hr⟩,⟨_,_,hh⟩,hx⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  exact ((hR.arrives_border hr hp i false).mono_left
    (hP.joint.trans (hh.joints S i))).congr' (hx.filter_mono (T.narrow_zone i 0))

include hc hp in
theorem MasterTrial.reaches_fence (h : T.MasterTrial y bg i g) (hA : M ≤ A) :
    ∃ (X : L.TargetFamily ℛ B (Y:=ι→ℂ)) (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),
      2 ≤ d ∧ X.TargetJets bg R ∧ Gaussian.Request.Receding R y C ℛ ∧
      X.anchor =ᶠ[ℛ] T.a ∘ Prod.fst ∧ T.flank i 0 ≤ X.fence i (U+1) A ∧ X.point =ᶠ[T.flank i 0] g := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨d,R,C,hd,hR,hr⟩,⟨k,hk,hh⟩,hx⟩ := h
  have hv := T.flank_le i 0
  refine ⟨X,d,R,C,hd,hR,hr,?_,?_,hx.filter_mono hv⟩
  · rw [hh.anchor]
    exact hP.mono fun _ hx => hx.1
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  have hz := hP.zone
  have hu := (hh.zone S (by linarith [hc.fixed.large]) hp (lt_add_one U) hk hz).mono fun _ h => h.1
  have hl : ∀ᶠ x in ℛ,∀ j < i,0 ≤ height j (X.point x) := by
    have hb := hR.budget_zone hr hc.analytic hc.symm hc.fixed hA (hp.trans (lt_add_one U).le) hu
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact ((hb.large j hj.le).eventually_ge_atTop 0).mono fun _ hx _ => hx
    exact .of_forall fun _ h => (hj h).elim
  have hδ := hh.margin_close S (hz.mono (fun _ h => h.1.2.1))
  have hm := (hδ.mono_left hv).add hP.flank
  simp only [sub_add_cancel,add_zero] at hm
  exact le_inf (le_inf hv (le_principal_iff.mpr ((hu.and hl).filter_mono hv))) (map_le_iff_le_comap.mp hm)

include hc hp in
theorem uniform_flanks {s : Set (Point n (ι→ℂ))} (he : s ∈ L.sampleBorder y bg i true) (B : ℝ) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {g : β × ℂ → Point n (ι→ℂ)},
        (∀ᶠ x in m,T.a x ∈ S) → T.MasterTrial y bg i g → ∀ᶠ x in T.flank i 0,g x ∈ s := by
  filter_upwards [uniform_fences he B (hp.trans (lt_add_one U).le),eventually_ge_atTop M] with A hA hu
  obtain ⟨S,hS,hA⟩ := hA
  refine ⟨S,hS,fun {β} {m} {p} {drift} T {g} ha h => ?_⟩
  obtain ⟨X,_,_,_,hd,hR,hr,he',he,hx⟩ := h.reaches_fence hc hp hu
  have ha' : ∀ᶠ x in T.points 0 (T.zone i),X.anchor x ∈ S := by
    filter_upwards [(T.anchor _ _).eventually ha,he'] with x ha he
    rw [he]
    exact ha
  filter_upwards [(hA X ha' hR hr hd).filter_mono he,hx] with x hx he using he ▸ hx

end Hilbert16.Flags.Layout.Moving
