module

public import Hilbert16.Flags.SeamVisit
public import Hilbert16.Flags.Variations.MirrorPilot

@[expose] public section

/-! The external inputs converge on moving thin strips and,
for each late parameter, on the corresponding individual ray. -/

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

lemma individual {p : β × ℂ→Prop} (hp : ∀ᶠ x in late m B,p x) :
    ∀ᶠ x in m,∀ᶠ z in onward,p (x,z) := by
  have ht : m ×ˢ onward ≤ late m B :=
    tendsto_id'.mp (late.arrives tendsto_fst (tendsto_snd.eventually (onward.real.eventually_ge_atTop (-B)))
      (onward.height.comp tendsto_snd) : Tendsto id (m ×ˢ onward) (late m B))
  exact (hp.filter_mono ht).curry

structure Pilot (m : Filter β) (B : ℝ) (y : ι→ℝ) (φ : β→ℂ→Y) : Prop where
  seam : SeamJets m B y φ
  rays : ∀ N,∀ᶠ x in m,RayJets y (φ x) N
  disc : ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
    ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (φ x.1) z ∧ ‖φ x.1 z‖ ≤ K

lemma Pilot.gaussian (h : Gaussian.Request.Receding Q y C m) : Pilot m B y ψ :=
  ⟨h.seamJets B,fun N => .of_forall fun x => (Q x).rayJets y N,gaussian_disc h⟩

variable (h : Pilot m B y φ)
include h
lemma Pilot.trace : PilotTrace (.empty : Profile n ι) m B φ φ :=
  ⟨h.disc,h.seam.regular.mono fun _ h => h.2,.of_forall fun _ => .of_forall fun _ => sub_self _⟩

lemma Pilot.mirror : ∀ᶠ x in late m B,φ x.1 (conj x.2) = star (φ x.1 x.2) := by
  simpa only [predictFrom,sub_self,add_zero] using (h.trace (n:=0)).reflect h.seam 0

lemma Pilot.seeded (d : ℕ) : Seeded (late m B) y d (φ ∘ Prod.fst) Prod.snd (uncurry φ) := by
  have hh := (h.trace (n:=0)).seeded h.seam (le_refl d)
  have he : (fun x => predictFrom d (φ x) (φ x))=φ := by
    funext x t;rw [predictFrom,sub_self,add_zero]
  rwa [he] at hh

lemma Pilot.limit : Tendsto (uncurry φ) (late m B) (𝓝 (lift y)) := by
  obtain ⟨C,hc⟩ := (h.seeded 0).recedes
  exact hc.target_limit

lemma Pilot.returns : ∀ᶠ x in m,Tendsto (φ x) onward (𝓝 (lift y)) := by
  obtain ⟨C,hC⟩ := (h.seeded 0).accurate
  filter_upwards [individual hC,h.rays 2] with x hx hr
  have hs : Seeded onward y 0 (fun _ => φ x) id (φ x) :=
    ⟨onward.real.eventually hr.regular,hr.limit.comp onward.real,
      fun k hk hu => (hr.jets k hk hu).comp onward.real,onward.height,C,hx⟩
  obtain ⟨C,hc⟩ := hs.recedes
  exact hc.target_limit

lemma Carrier.fromPilot (hg : Carrier L B y bg P g y') (ha : Tendsto a m l) :
    SolvedTrace P L bg a m B y' (state g a φ) φ ∧ ∀ N,∀ᶠ x in m,RayJets y' (state g a φ x) N :=
  ⟨hg.solved ha h.seam h.disc,fun N => hg.rays ha (h.rays N)⟩

end Hilbert16.Flags.RealProfile


