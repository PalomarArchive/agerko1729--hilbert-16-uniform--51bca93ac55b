module

public import Hilbert16.Flags.IndividualRay
public import Hilbert16.Flags.DeckRestore

@[expose] public section

/-! The predictor and the two protected stages attain holomorphic
tests at each late anchor individually. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)


local notation "t" => (Fin.val i+1)
local notation "F" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)



def Held (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (A B p ε : ℝ) (d : ℕ) :=
  ∃ C ≥ 0,∀ᶠ x in late m B,∀ v,D.protectedAt bg B A p v x →
    ‖D.shift bg ε v x.1 x.2 - D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3)

include H in
omit [m.NeBot] in
lemma Data.holds : ∀ᶠ ε in 𝓝[>] (0:ℝ),D.Held bg A B p ε d :=
  H.draft.near H.analytic H.symmetry H.rows H.fixed H.ample H.low

def Reaches (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (d : ℕ) :=
  ∀ᶠ a in m,∃ ha : L.FixedAnchor (D.a a),∀ R₀:ℝ,(address ha R₀ bg (D.seed a)).Sampling bg y d

omit [m.NeBot] in
theorem reaches {φ : β→ℂ→ι→ℂ} (hd : 0 < d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (he : D.seed = fun a => predict d (φ a)) (ht : ∀ᶠ a in m,RayJets y (φ a) (d+2)) : D.Reaches bg y d := by
  filter_upwards [D.far.eventually L.fixed_anchors,ht] with a ha ht
  rw [he]
  exact ⟨ha,fun R₀ => ht.sampling ha R₀ hd hg⟩

include h hR H hu G
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
include he hr
attribute [local irreducible] Moving.points
omit [m.NeBot] in
theorem Bounds.individual_trial : ∀ᶠ a in m,(T.D a).moving.MasterTrial y bg i (Moving.restrictAt a F) := by
  obtain ⟨C,_,hC⟩ := he
  have hv : ∀ᶠ x in ℛ,∀ v,v = 0 ∨ v = t →
      ‖V ε v x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3) ∧
        V ε v x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
    have ha := H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small
    filter_upwards [hC.filter_mono (h.late hR),ha.filter_mono (h.late hR),G.protected h hR] with x hx ha hp v hv
    refine ⟨hx v ?_,(ha v).2⟩
    rcases hv with rfl|rfl
    · exact .inl rfl
    exact hp
  filter_upwards [T.each hv,h,hr] with a hv ha hr
  obtain ⟨ha',hr⟩ := hr
  let S := (T.D a).moving
  let e := S.points 0 (S.zone i)
  let π := onward.arrives (T.D a) i
  let Y := fun u : ℂ→ι→ℂ => (address ha' R₀ bg u).reindex π
  let Y₀ := Y (D.seed a)
  let Y₁ := fun v => Y (V ε v a)
  have hS : S.Origin i (Y₁ 0) := .of_forall fun _ => ⟨ha.1.symm,ha.2.symm,rfl⟩
  have hy : Y₀.Sampling bg y d := (hr R₀).reindex π
  have hx (v) (hz : v=0 ∨ v=t) : (Y₁ v).Sampling bg y d ∧ Y₀.Shift (Y₁ v) d := by
    refine hy.retarget H.analytic rfl rfl (.of_forall fun _ _ _ => rfl) ?_ (IsBigO.of_bound C ?_)
    · filter_upwards [hv] with x hv j _
      exact (hv v hz).2.fun_comp (bg j)
    filter_upwards [hv] with x hv
    change ‖V ε v a x.2 - D.seed a x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
    rw [Real.norm_of_nonneg (by positivity)]
    exact (hv v hz).1
  obtain ⟨h₀,ha⟩ := hx 0 (.inl rfl)
  obtain ⟨h₁,hb⟩ := hx t (.inr rfl)
  refine hS.trial (by have := H.reserve;omega : 2 ≤ d) (by linarith [H.room] : U ≤ (d:ℝ)) h₀ h₁ ?_ ?_
  · refine ⟨rfl,rfl,fun j => (hb.speed j).trans (ha.speed j).symm,ha.height,fun j hj => ?_⟩
    refine ((hb.bound j hj).add (ha.symm.bound j hj)).congr' ?_ .rfl
    exact .of_forall fun _ => sub_add_sub_cancel _ _ _
  exact .of_forall fun x => D.scene_point bg B _ (a,x.2)

end Deck
end Hilbert16.Flags.Layout

