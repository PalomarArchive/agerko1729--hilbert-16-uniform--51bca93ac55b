module

public import Hilbert16.Flags.SeamChecked
public import Hilbert16.Flags.Intrinsic.PacketGap
public import Hilbert16.Flags.Intrinsic.PacketResidual

@[expose] public section

/-! Travel on the shifted samples controls residuals of
arbitrary order and the jumps between adjacent raw rows. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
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

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
local notation "Λ" => moving l B
local notation "X₀" => base L bg a φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

local notation "profiles" => Accepts L bg P g b y y' S E'

variable {u' : ℝ} {U₁ : ι→ℂ}

variable [m.NeBot]
    {ht : (restored P L bg a ha r k (state g a φ) φ).Data bg y' M A B₀ p r N}
    (h : Voyage (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht T ε S E')
include h

omit [m.NeBot] in
lemma Voyage.analytic (hp : Pilot m B₀ y φ) (hg : Section L B₀ y bg P g y')
    (hh : Hol (moving l B₀) y L bg g D.root) :
    ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (Moving.sectionAt x.1 (D.root ∘ X (n+1))) (x.2.re:ℂ) := by
  let u : β × ℂ→ℝ := re ∘ Prod.snd
  let b' := a ∘ (Prod.fst : β × ℂ → β)
  have he : Tendsto (fun z => (b' z,u z)) (late m B₀) (moving l B₀) :=
    (ha.comp late.far).prodMk (tendsto_principal.mpr late.low)
  have hs : Curves (late m B₀) u (φ ∘ Prod.fst) y 0 := ⟨hp.seam.regular,hp.seam.limit,fun j hj _ => hp.seam.jets j hj⟩
  have hv := (hs.reaches he).eventually (hg.charts.analytic hh)
  rw [route_last]
  refine Filter.Eventually.filter_mono (h.site.late h.back) ?_
  filter_upwards [hv,hs.enter (a:=b'),hp.seam.regular,ht.rows.germ (hg.toCarrier.seam ha hp.seam)] with x hv he hφ hr
  rw [he] at hv
  have hu : AnalyticAt ℂ (readArc F a φ x.1) (x.2.re:ℂ) := hv.comp_of_eq (analyticAt_id.prod hφ.1) rfl
  refine hu.congr ?_
  filter_upwards [hr] with z hz
  exact congrArg (fun w => D.root (L.jointPoint bg (a x.1) (z,w))) hz.symm

lemma Voyage.reports (hf : (C').panel.Fits J D) (hc : D.Clean) (hp : Pilot m B₀ y φ)
    (hg : Section L B₀ y bg P g y') (hh : Hol (moving l B₀) y L bg g D.root)
    (hb : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (he : EdgeTest S E' D A R₀ U)
    (hz : T.Pilot (fun x => D.centerValue (b (φ x.1 x.2))) 0)
    (hB : B≤B₀) (hu : 2≤u') (hq : u' < q) (hr : u' ≤ (r:ℝ))
    (hs : ∀ᶠ x in m,T.stage (2*D.trimCost+1) x ≤ -B) :
    (𝒟).Measured bg B A u' D ∧ (𝒟).Jumps bg B A u' D := by
  have ht' := h.traversal hf hp hb hj
  have ha' := ha.congr' ((seam_anchors h.site).mono fun _ h => h.symm)
  have he' := he T ha' h.outward
  have hsp := ht'.spans (clean_cleared hc hf.legal) h.side he' hz (h.analytic hp hg hh)
  exact ⟨h.bounds.measured h.site ht hB h.back hu hq hr hs h.small hsp,
    h.bounds.jumps h.site ht hB h.back hu hq hr hs hf hc h.side (he'.later (Nat.zero_le _))⟩

end Hilbert16.Flags.RealProfile


