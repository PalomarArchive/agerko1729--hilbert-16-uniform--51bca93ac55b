module

public import Hilbert16.Flags.SeamPilot
public import Hilbert16.Flags.SeamGerm
public import Hilbert16.Flags.SeamTrace

@[expose] public section

/-! Read a horizontal analytic representative of the top
field and the ordinary terminal representative on a restored
deck. The same computation works for their derivatives. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
local notation "ψ" => (fun x => Gaussian.Request.path (Q x) y 1 0)

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

def base (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (a : β→α) (φ : β→ℂ→Y)
    (b : Y→Y) (x : β × ℂ) := L.jointPoint bg (a x.1) (x.2,b (φ x.1 x.2))
def Agreement (e : Filter (α × ℝ)) (y : ι→ℝ) (H G : α→E→ℂ) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,H x.1.1 =ᶠ[𝓝 (enter (parameter x))] G x.1.1

local notation "X" => route 𝒟 bg ε (base L bg a φ b)
variable (hv : (restored P L bg a ha r k (state g a φ) φ).At bg ε T)
include hv
lemma seam_anchors : ∀ᶠ x in m,T.a x=a x := by
  filter_upwards [hv] with x hx
  exact hx.1

lemma zero_agrees :
    ∀ᶠ x in T.points 0 (T.zone 0),(base L bg a φ b x).1 0 = T.Z 0 x := by
  filter_upwards [(T.anchor _ _).eventually (seam_anchors hv)] with x hx
  change Complex.exp (L.jointPath (a x.1) bg 0 _) = Complex.exp (L.path (T.a x.1) (T.b x.1) 0 x.2)
  have he : T.a x.1=a x.1 := hx
  rw [he,L.jointPath_free L.zero_free (T.b x.1)]
  rfl

lemma restored_trace (hR : (𝒟).Rows bg B A p r) (hφ : SeamJets m B y φ)
    (hg : SeamJets m B y' (state g a φ)) (hB : ∀ᶠ x in m,-B ≤ u x)
    (hs : ∀ᶠ x in m,T.stage (2*D.trimCost+1) x ≤ u x)
    (he : Agreement (moving l B) y F H) :
    Trace T X D H (D.centerValue ∘ b) a φ u := by
  have ht : Tendsto (fun x => (x,(u x:ℂ))) m (late m B) :=
    late.arrives tendsto_id hB tendsto_const_nhds
  have hu : Curves m u φ y 0 :=
    ⟨ht.eventually hφ.regular,hφ.limit.comp ht,fun j hj hu => (by omega)⟩
  have hj := hu.reaches (ha.prodMk (tendsto_principal.mpr hB))
  refine ⟨(seam_anchors hv).and hs,fun _ => rfl,?_⟩
  rw [route_last]
  filter_upwards [ht.eventually (hR.germ hg),hu.regular,hj.eventually he,hu.enter (a:=a)]
    with x hg hφ he hs
  rw [hs] at he
  have hγ : ContinuousAt (arc (φ x)) (u x:ℂ) := continuousAt_id.prodMk hφ.1.continuousAt
  filter_upwards [hg,hγ.tendsto.eventually he] with w hg he
  change D.root (L.jointPoint bg (a x) (w,(𝒟).row (Fin.last n) x w)) = _
  rw [hg]
  exact he

end Hilbert16.Flags.RealProfile



