module

public import Hilbert16.Flags.SeamReturns
public import Hilbert16.Flags.SeamPrepared

@[expose] public section

/-! Uniformity of a prepared real graph over all late anchors.
A fixed side exponent and backstep are chosen before the
buffer, interpolation order and final anchor neighborhood. -/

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

variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
local notation "Λ" => moving l B
local notation "X₀" => base L bg a φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

variable {t : PanelGate l} {hU : 2≤U}
local notation "G₀" => rawGate L bg y P g b
local notation "V" => rawTriple L bg y P g b
local notation "samples" => GateRegister.samples G₀ t
local notation "singles" => GateRegister.individuals G₀ t
local notation "groups" => GateTriple.groups V t
local notation "profiles" => Accepts L bg P g b y y samples singles
attribute [local irreducible] Layout.sampleBorder

variable {u' : ℝ} {U₁ : ι→ℂ}


structure Ready (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (b : Y→Y) (y : ι→ℝ) (M : ℝ) : Prop where
  context : L.FreezeContext M y bg
  sections : ∀ B,Section L B y bg P g y
  prepared : Prepared P L bg y
  reflects : P.Reflects y
  ordinary : b=P.ordinary L bg
  analytic : AnalyticAt ℂ b (lift y)
  fixes : b (lift y)=lift y
  mirror : ∀ᶠ x in 𝓝 (lift y),b (star x)=star (b x)

variable (h : Ready L bg P g b y M) (t)
include h

lemma Ready.stable : StableTests L bg P g b y samples singles M := by
  intro R₀ q hq
  obtain ⟨N,hN⟩ := exists_nat_gt (q+2)
  have hU : 2 ≤ q+1 := by linarith
  refine ⟨q+1,lt_add_one q,q+2,by linarith,R₀+2,le_rfl,N,hU,hN.le,?_⟩
  exact rawGate_stable hU (by linarith) h.analytic h.fixes h.mirror (h.sections _).toCarrier (by linarith) t

lemma Ready.adequate : Adequate L bg P g b y samples singles M :=
  (h.stable t).adequate h.context (fun B => (h.sections B).toCarrier) h.prepared h.reflects

lemma Ready.enables (hU : 2 ≤ U) (hR : R₀ ≤ B₀) (hp : U < p) (hN : p ≤ (N:ℝ)) :
    ∀ᶠ A in atTop,∀ᶠ r in atTop,∀ᶠ k in atTop,
      profiles M A B₀ p R₀ U q r k N hU ∧ t.Enables A R₀ U r k ∧ r ≤ k ∧ p ≤ (r:ℝ) := by
  have h₀ := h.prepared.data h.context h.reflects B₀ p (hU.trans hp.le) N hN
  have hs := rawGate_stable (q:=q) (M:=M) (N:=N) hU hR h.analytic h.fixes h.mirror (h.sections _).toCarrier hp t
  filter_upwards [hs,h₀,t.enables_late R₀ U] with A hs hd he
  filter_upwards [hs,hd,he,eventually_ge_atTop N] with r hs hd he hr
  filter_upwards [hs,hd,he,eventually_ge_atTop r] with k hs hd he hk
  refine ⟨?_,he,hk,hN.trans (Nat.cast_le.mpr hr)⟩
  intro β m _ a ha φ hφ
  have hv := hd ha ((h.sections (B₀+2)).toCarrier.fromPilot (hφ _) ha).1
  exact ⟨hv,hs ha hφ hv⟩

theorem Ready.registrations (B u : ℝ) (hu : 2≤u) :
    ∀ᶠ A in atTop,∃ d>0,∃ W' ∈ l,
      (∀ a ∈ W',∃ F' ∈ groups,F'.A=A ∧ F'.a=a ∧ P.CoversLandings bg y b u d F') ∧
      P.Returns L bg y B A u d W' samples singles groups := by
  obtain ⟨N,hN⟩ := exists_nat_gt (u+3)
  have hU : 2≤u+2 := by linarith
  have h₀ := h.enables t (q:=u+1) (R₀:=B) (B₀:=B+2) hU (by linarith) (by linarith) hN.le
  filter_upwards [h₀] with A h₀
  obtain ⟨r,h₀⟩ := h₀.exists
  obtain ⟨k,ha,he,hk,hr⟩ := h₀.exists
  have hr' : u ≤ (r:ℝ) := by linarith
  have hW := ha.batch (h.sections _) h.analytic h.fixes h.mirror le_rfl hu (by linarith) (by linarith)
    (by linarith) hr' hk (d:=k+2) le_rfl he
  refine ⟨k+2+1,by omega,_,hW,fun _ h => h,?_⟩
  intro γ μ _ T φ hl hW'
  by_cases hm : Tendsto T.anchor μ l
  · exact ha.sample h.ordinary (h.sections B) (by linarith) hu (by linarith) hr' hk (by omega) (hl.origin hm)
  obtain ⟨a,_,ha',ht⟩ := T.far.resolve_left hm
  obtain ⟨x,hx,hx'⟩ := (hW'.and ha').exists
  rw [hx'] at hx
  obtain ⟨V',hV,hA,hv,hs⟩ := hx
  change V'.a=a at hv
  rw [←hv] at ha'
  obtain ⟨π,hπ⟩ := hs hl ha' ht
  rw [h.ordinary] at hπ
  have h₁ := hπ.returned (S:=samples) («E»:=singles) ha' hV hm
  rwa [hA] at h₁

end Hilbert16.Flags.RealProfile

