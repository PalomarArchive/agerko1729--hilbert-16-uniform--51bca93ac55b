module

public import Hilbert16.Flags.ProfileAnchor
public import Hilbert16.Flags.ProfileFollows

@[expose] public section

/-! Regularity and growth of a true movement in an
ordinary slot along the previously solved section. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
local notation "𝓜" => H.masks
local notation "𝓦" => Complex.re ∘ Z
local notation "𝓡" => P.restore L bg (i.val+1)
local notation "𝓚" => pivot L bg (i.val+1) D v 𝓡

variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
local notation "Γ" => (fun x => P.arc L bg i v (a x))
local notation "𝒚" => uncurry Γ
local notation "𝒙" => (fun x : κ × ℂ => lowerPoint i (𝒚 x))
local notation "𝒂" => (fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
local notation "𝓙" => J.masks


def Captured (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (v : Y) (a : κ → X) (e : Filter (κ × ℂ)) :=
  ∀ᶠ x in e,∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (a x.1)) x.2) r

theorem Captured.derivative (hc : P.Captured L bg i v a e) (hp : P.Healthy bg J) :
    ∀ᶠ x in e,DifferentiableAt ℝ (Prod.snd ∘ Γ x.1) x.2 ∧
      ∀ d,Response.velocity Γ d x = fderiv ℝ 𝓡 (𝒙 x) (0,d • v) := by
  filter_upwards [hc,hp.localRoot,(hp.live.exp 1).regular] with x hh hs hd
  obtain ⟨r,hr⟩ := hh
  have he := hr.translate hs (arc_free (P:=P) (L:=L) (bg:=bg) (i:=i) (v:=v) (a x.1) x.2) rfl
  let A := (ContinuousLinearMap.id ℂ ℂ).smulRight ((0,v) : X)
  have ha : HasFDerivAt (shift v (𝒂 x)) (A.restrictScalars ℝ) x.2 := by
    have heq : shift v (𝒂 x) = fun z => 𝒂 x+A z := by
      funext z;ext <;> simp [shift,A]
    rw [heq];exact ((A.restrictScalars ℝ).hasFDerivAt).const_add _
  let u := shift v (𝒂 x) x.2
  let g := fun z => shift v (𝒂 x) z+(𝒙 x-u)
  have hg : HasFDerivAt g (A.restrictScalars ℝ) x.2 := ha.add_const _
  have ht : g x.2 = 𝒙 x := by simp [g,u]
  have he' : Prod.snd ∘ Γ x.1 =ᶠ[𝓝 x.2] 𝓡 ∘ g := he.comp_tendsto ha.continuousAt.tendsto
  have hz : HasFDerivAt 𝓡 (fderiv ℝ 𝓡 (𝒙 x)) (g x.2) := by
    rw [ht];exact (hd.differentiableAt (by simp)).hasFDerivAt
  have hv := (hz.comp x.2 hg).congr_of_eventuallyEq he'
  refine ⟨hv.differentiableAt,fun d => ?_⟩
  rw [Response.velocity,hv.fderiv]
  change fderiv ℝ 𝓡 (𝒙 x) (d • (0,v)) = _
  rw [show d • ((0,v) : X) = (0,d • v) by simp]

theorem Captured.growth (hc : P.Captured L bg i v a e) (hp : P.Healthy bg J) (d : ℂ) :
    ExpBound e (𝓙).V (Response.velocity Γ d) := by
  have hv := (hp.live.exp 1).size 1 le_rfl
  refine hv.prod (ExpBound.const J.large ((0,d • v) : X)) ?_
  filter_upwards [hc.derivative hp] with x hx
  rw [hx.2,norm_iteratedFDeriv_one]
  exact ContinuousLinearMap.le_opNorm _ _

theorem Captured.slide (hc : P.Captured L bg i v a e) (hp : P.Healthy bg J) : Sliding L i bg e Γ := by
  refine ⟨.of_forall fun x => .of_forall fun t => ⟨L.rebuild_balanced _ _,?_⟩,(hc.derivative hp).mono fun _ h => h.1⟩
  intro j _ hj
  change L.regenerated bg j _ = L.regenerated bg j _; rw [L.regenerated_free bg hj,L.regenerated_free bg hj]

end Profile
end Hilbert16.Flags.Layout
