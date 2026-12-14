module

public import Hilbert16.Flags.SeamReports

@[expose] public section

/-! On the real ray every level of a protected path reads
the same full state. Analyticity there suffices for continuation. -/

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
theorem Voyage.ray (hp : Pilot m B₀ y φ) (hg : Section L B₀ y bg P g y')
    (hh : Hol (moving l B₀) y L bg g D.root) (hs : ∀ᶠ x in m,T.stage 0 x ≤ 0) :
    ∀ᶠ x in m,AnalyticOnNhd ℝ (fun t : ℝ => D.root (X (n+1) (x,t))) (Ici 0) := by
  filter_upwards [hs,T.every.mp (h.analytic hp hg hh)] with x hx ha u hu
  have hu' := hx.trans hu
  have hh := ha (u:ℂ) ((T.D x).ray_zone _ ((T.back 0 x).le.trans hu')) hu'
  exact (hh.restrictScalars (𝕜:=ℝ)).comp (ofRealCLM.analyticAt _)

omit [m.NeBot] in
theorem Voyage.at_zero (hB : 0 ≤ B₀) :
    ∀ᶠ x in m,∀ i : Fin (n+1),X (i.val+1) (x,0) = L.jointPoint bg (a x) (0,g (a x) (0,φ x 0)) := by
  have hm : Tendsto (fun x => (x,(0:ℂ))) m (late m B₀) :=
    late.arrives tendsto_id (.of_forall fun _ => neg_nonpos.mpr hB) tendsto_const_nhds
  filter_upwards [hm.eventually (ht.axis h.small)] with x hx i
  have he := (hx (i.val+1)).2.eq_of_nhds
  change (𝒟).shift bg ε (i.val+1) x (0:ℝ)=predict r (state g a φ x) (0:ℝ) at he
  rw [predict_axis,ofReal_zero] at he
  exact congrArg (fun w => L.jointPoint bg (a x) (0,w)) he

end Hilbert16.Flags.RealProfile
