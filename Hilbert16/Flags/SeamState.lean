module

public import Hilbert16.Flags.SeamTransport
public import Hilbert16.Flags.SeamMeasured

@[expose] public section

/-! The entire real state, including any desired scalar
component of the root, recedes under horizontal substitution. -/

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
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {l : Filter α} {B : ℝ}
local notation "𝒞" => (α × ℝ) × (ℂ → (ι→ℂ))

variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
local notation "𝒫" => probes e y N
local notation "𝓤" => readArc F a φ

variable {n : ℕ} {f : Frame α} {L : Layout f l n}

variable {d : ℕ}
open DiscEstimate
variable {b c : ℝ} 
variable {κ : Type} [Fintype κ] {g : α→ℂ × (ι→ℂ) → κ→ℂ} {y' : κ→ℝ}
open Layout.Deck

def state (g : α → E → κ→ℂ) (a : β→α) (φ : β→ℂ→Y) (x : β) := g (a x) ∘ arc (φ x)
def project (g : α → E → κ→ℂ) (j : κ) (a : α) (w : E) := g a w j

structure State (e : Filter (α × ℝ)) (y : ι→ℝ) (g : α→E→κ→ℂ) (y' : κ→ℝ) (N : ℕ) : Prop where
  field : ∀ i,RealField e y (project g i)
  quiet : ∀ i,Observes e y (project g i) (y' i) N

theorem State.curves (hg : State e y g y' N) (h : Curves m u φ y N) (ha : Tendsto (fun x => (a x,u x)) m e) :
    Curves m u (state g a φ) y' N := by
  have hs i := hg.quiet i ha h
  have hv : ∀ᶠ x in m,AnalyticAt ℂ (state g a φ x) (u x:ℂ) ∧
      ∀ᶠ t:ℝ in 𝓝 (u x),lift (retract (state g a φ x t))=state g a φ x t := by
    filter_upwards [eventually_all.mpr fun j => (hg.field j).arcs h ha] with x hh
    refine ⟨AnalyticAt.pi (fun j => (hh j).1),?_⟩
    filter_upwards [eventually_all.mpr fun j => (hh j).2] with t ht
    exact funext fun j => Complex.ext rfl (ht j).symm
  refine ⟨hv,tendsto_pi_nhds.mpr (fun j => (hs j).limit),fun k hk hN => tendsto_pi_nhds.mpr fun j => ?_⟩
  exact ((hs j).positive k hk hN).congr' (hv.mono fun _ hx => project_jet hx.1 j k)

lemma State.seam (hg : ∀ N,State (moving l B) y g y' N) (ha : Tendsto a m l)
    (h : SeamJets m B y φ) : SeamJets m B y' (state g a φ) := by
  let x : β × ℂ → α := a ∘ Prod.fst
  let w : β × ℂ → ℝ := re ∘ Prod.snd
  have ht : Tendsto (fun z => (x z,w z)) (late m B) (moving l B) :=
    (ha.comp late.far).prodMk (tendsto_principal.mpr late.low)
  have hs (N) : Curves (late m B) w (state g x (φ ∘ Prod.fst)) y' N :=
    (hg N).curves ⟨h.regular,h.limit,fun k hk _ => h.jets k hk⟩ ht
  exact ⟨(hs 0).regular,(hs 0).limit,fun k hk => (hs k).stops k hk le_rfl⟩

lemma State.ray {x : α} {ψ : ℂ→Y} (hg : State (fixed x) y g y' N) (h : RayJets y ψ N) :
    RayJets y' (g x ∘ arc ψ) N := by
  have ht : Curves (atTop:Filter ℝ) id (fun _ => ψ) y N := ⟨h.regular,h.limit,h.jets⟩
  have hv := hg.curves (a:=fun _ => x) ht tendsto_map
  exact ⟨hv.regular,hv.limit,hv.stops⟩

theorem State.rays (hg : ∀ᶠ x in l,State (fixed x) y g y' N) (ha : Tendsto a m l)
    (h : ∀ᶠ x in m,RayJets y (φ x) N) : ∀ᶠ x in m,RayJets y' (state g a φ x) N := by
  filter_upwards [ha.eventually hg,h] with x hg h
  exact hg.ray h

end Hilbert16.Flags.RealProfile

