module

public import Hilbert16.Flags.SpanSamples
public import Hilbert16.Flags.ResponseAngular
public import Hilbert16.Flags.NearAverage

@[expose] public section

/-! Transition filters on independent receding samples. On collars
the order of limits retains the fixed-width estimates. The side
filter allows every fixed buffer and vanishing angular margin. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {φ : γ → β} (hφ : Tendsto φ k m) (v : ι → ℂ) (s : γ → ℂ)

variable (P) (i : Fin (n+1))

def margin (x : β) := L.rate (P.anchor x) (P.background x) i (P.place x).re * L.cosine (P.anchor x) (P.background x) i (P.place x)

def cuff (ε : ℝ) := m ⊓ 𝓟 {x | P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε}
def joint := (𝓝[>] (0:ℝ)).bind (P.cuff i)

def rim (p : ℝ) := m ⊓ (⨅ A : ℝ,𝓟 {x | P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i}) ⊓
  comap (P.margin i) (𝓝 0)

variable {i}
def border (p : ℝ) (i : Fin (n+1)) (side : Bool) := if side then P.rim i p else P.joint i

lemma joint_le (i) : P.joint i ≤ m := fun _ h => eventually_bind.mpr (.of_forall fun ε => (show P.cuff i ε ≤ m from inf_le_left) h)
lemma rim_le (i p) : P.rim i p ≤ m := inf_le_left.trans inf_le_left
lemma border_le (p i side) : P.border p i side ≤ m := by
  cases side
  · exact P.joint_le i
  exact P.rim_le i p

lemma rim_zone (i p A) : ∀ᶠ x in P.rim i p,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i :=
  le_principal_iff.mp ((inf_le_left.trans inf_le_right).trans (iInf_le _ A))

lemma rim_margin (i p) : Tendsto (P.margin i) (P.rim i p) (𝓝 0) := tendsto_comap.mono_left inf_le_right

end Hilbert16.Flags.Layout.TargetFamily

namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)

def sampleBorder (i : Fin (n+1)) (side : Bool) : Filter (Point n (ι → ℂ)) where
  sets := {s | ∀ {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y:=ι → ℂ)) {Q : β → Gaussian.Request ι d},
      P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ p → ∀ᶠ x in P.border p i side,P.point x ∈ s}
  univ_sets := @fun _ _ _ _ _ _ _ _ _ _ _ _ => univ_mem
  sets_of_superset := @fun _ _ h he _ _ _ _ _ _ _ P _ hP ht hp => (h P hP ht hp).mono fun _ x => he x
  inter_sets := @fun _ _ h he _ _ _ _ _ _ _ P _ hP ht hp => (h P hP ht hp).and (he P hP ht hp)

variable {L y bg} {P : L.TargetFamily m B (Y:=ι → ℂ)} {Q : β → Gaussian.Request ι d}

theorem TargetFamily.TargetJets.arrives_border (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool) :
    Tendsto P.point (P.border p i side) (L.sampleBorder y bg i side) := by
  rcases m.eq_or_neBot with hm|hm
  · rw [show P.border p i side = ⊥ from bot_unique ((P.border_le ..).trans_eq hm)]
    simp
  exact fun _ he => he P h ht hp

end Hilbert16.Flags.Layout
