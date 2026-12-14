module

public import Hilbert16.Flags.Segment.Site
public import Hilbert16.Flags.Segment.Restore

@[expose] public section

/-! Before applying the chain rule along an actual motion
we regenerate the triangular scales in the live and frozen
formulas. This retains all finite-order cutoff estimates. -/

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

open Response
variable {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)} {δ : ℝ}
local notation "𝒜" => T.points 0 (T.active i δ)
local notation "x₀" => lowerPoint i ∘ g
local notation "γ" => T.independentCurve i g

def resetFormula (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (S : RowFormula n (ι→ℂ)) : RowFormula n (ι→ℂ) :=
  ⟨S.live ∘ reset L i bg,fun z => S.frozen z ∘ reset L i bg⟩

theorem reset_samples {H : Response.Site L i g Prod.snd 𝒜} (ha : Response.Active H bg (lift y))
    (hs : samples L i g Prod.snd bg F S 𝒜) :
    samples L i g Prod.snd bg F (resetFormula L bg i S) 𝒜 := by
  obtain ⟨hf,he⟩ := H.equivalent.mp hs
  have hb : (x₀) =ᶠ[𝒜] Reexpansion.read (fun _ => reset L i bg) (x₀) :=
    ha.exacts.mono fun _ h => (reset_here h).symm
  apply H.restore ((hf.shift hb).comp (f:=fun _ => reset L i bg) (x:=x₀) ha.reset)
  filter_upwards [he] with x hx
  filter_upwards [hx] with w hw v hv he
  change F v = S.live (reset L i bg w)
  rw [←he,reset_here hv]
  exact he.symm ▸ hw _ hv he

theorem Restores.read_curve (ht : T.Restores bg i g) {H : Response.Site L i g Prod.snd 𝒜}
    (ha : Response.Active H bg (lift y)) (hs : samples L i g Prod.snd bg F S 𝒜)
    (hv : ∀ᶠ x in 𝒜,ContinuousAt (γ x) x.2) :
    ∀ᶠ x in 𝒜,sectionAt x.1 (F ∘ g) =ᶠ[𝓝 x.2] (resetFormula L bg i S).live ∘ γ x := by
  have he := (H.equivalent.mp hs).2
  filter_upwards [ht.independent.filter_mono (T.active_zone i δ 0),he,(ha.reset.pair 1).exp.regular,hv]
    with x hx he hr hv
  have h₁ : (reset L i bg) (γ x x.2) = lowerPoint i (g x) := hx.2.self_of_nhds.2
  have h₂ : Tendsto (reset L i bg ∘ γ x) (𝓝 x.2) (𝓝 (lowerPoint i (g x))) := by
    rw [←h₁]
    have hr : ContinuousAt (reset L i bg) (γ x x.2) := by rw [hx.1];exact hr.continuousAt
    exact hr.comp hv
  filter_upwards [hx.2,h₂.eventually he] with z hz he using he _ hz.1 hz.2.symm

end Hilbert16.Flags.Layout.Moving
