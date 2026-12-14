module

public import Hilbert16.Flags.SeamBase

@[expose] public section

/-! Independent analytic arcs can be shifted by a receding
trial value held constant along each horizontal arc. -/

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
structure Curves (m : Filter β) (u : β → ℝ) (φ : β → ℂ → Y) (y : ι → ℝ) (N : ℕ) : Prop where
  regular : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (u x:ℂ) ∧ ∀ᶠ t:ℝ in 𝓝 (u x),lift (retract (φ x t)) = φ x t
  limit : Tendsto (fun x => φ x (u x)) m (𝓝 (lift y))
  stops : ∀ k,0 < k → k ≤ N → Tendsto (fun x => iteratedDeriv k (φ x) (u x:ℂ)) m (𝓝 0)

def testPoint (a : β→α) (u : β→ℝ) (φ : β→ℂ→Y) (x : β) : Z := ((a x,u x),retract (φ x (u x)))
def arc (φ : ℂ→Y) (w : ℂ) := (w,φ w)
def readArc (F : α→E→ℂ) (a : β→α) (φ : β→ℂ→Y) (x : β) := F (a x) ∘ arc (φ x)
def shiftArc (v : ι→ℝ) (φ : β→ℂ→Y) (t : β→ℝ) (x : β) (w : ℂ) := φ x w + (t x:ℂ) • lift v

variable (h : Curves m u φ y N) (ha : Tendsto (fun x => (a x,u x)) m e)
include h
lemma Curves.weaken {k} (hk : k ≤ N) : Curves m u φ y k := ⟨h.regular,h.limit,fun _ hj h' => h.stops _ hj (h'.trans hk)⟩

lemma Curves.enter : ∀ᶠ x in m,RealProfile.enter (parameter (testPoint a u φ x)) = arc (φ x) (u x) :=
  h.regular.mono fun _ hx => Prod.ext rfl hx.2.self_of_nhds

include ha in
lemma Curves.reaches : Tendsto (testPoint a u φ) m Ω := by
  have hc : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  exact ha.prodMk (hc.continuousAt.tendsto.comp h.limit)

lemma Curves.shift {t : β→ℝ} (ht : Tendsto t m (𝓝 0)) : Curves m u (shiftArc v φ t) y N := by
  refine ⟨?_,?_,fun k hk hN => (h.stops k hk hN).congr' ?_⟩
  · filter_upwards [h.regular] with x hx
    refine ⟨hx.1.add analyticAt_const,?_⟩
    filter_upwards [hx.2] with w hw
    funext j
    change ((φ x w j+(t x:ℂ)*v j).re:ℂ) = _
    change _ = φ x w j+(t x:ℂ)*v j
    have he : ((φ x w j).re:ℂ) = φ x w j := congrFun hw j
    rw [←he,←ofReal_mul,←ofReal_add];rfl
  · simpa only [shiftArc,ofReal_zero,zero_smul,add_zero,comp_apply] using
      h.limit.add (((continuous_ofReal.tendsto _).comp ht).smul_const (lift v))
  filter_upwards [h.regular] with x hx
  change _ = iteratedDeriv k (φ x + fun _ => (t x:ℂ) • lift v) _
  rw [iteratedDeriv_add hx.1.contDiffAt contDiffAt_const]
  simp [iteratedDeriv_const,hk.ne']

include ha in
theorem RealField.arcs (hf : RealField e y F) : ∀ᶠ x in m,AnalyticAt ℂ (readArc F a φ x) (u x:ℂ) ∧
    ∀ᶠ t:ℝ in 𝓝 (u x),(readArc F a φ x t).im=0 := by
  filter_upwards [h.regular,(h.reaches ha).eventually hf,h.enter (a:=a)] with x hx hf he
  have hp : AnalyticAt ℂ (arc (φ x)) (u x:ℂ) := analyticAt_id.prod hx.1
  refine ⟨hf.1.comp_of_eq hp he.symm,?_⟩
  have ht := (leave.continuous.tendsto _).comp (hp.continuousAt.tendsto.comp (continuous_ofReal.tendsto (u x)))
  filter_upwards [ht.eventually hf.2,hx.2] with t ht hv
  change (F (a x) ((t:ℂ),lift (retract (φ x t)))).im=0 at ht
  rw [hv] at ht
  exact ht

omit h
def Observes (e : Filter (α × ℝ)) (y : ι→ℝ) (F : α→E→ℂ) (c : ℂ) (N : ℕ) :=
  ∀ {β : Type} {m : Filter β} {a : β→α} {u : β→ℝ} {φ : β→ℂ→Y},
    Tendsto (fun x => (a x,u x)) m e → Curves m u φ y N →
      QuietThrough m (ofReal ∘ u) (readArc F a φ) c N

end Hilbert16.Flags.RealProfile


