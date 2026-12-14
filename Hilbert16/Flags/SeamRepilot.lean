module

public import Hilbert16.Flags.SeamProbe
public import Hilbert16.Flags.DeckDraft

@[expose] public section

/-! An entire Gaussian arc reproduces any prescribed real
finite jet. Higher interpolation orders are set to zero. -/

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


open Layout.Deck
def repilot (N d : ℕ) (g : ℂ→Y) (u : ℝ) : Gaussian.Request ι d :=
  ⟨u,lift (retract (g u)),retract (g u),fun j => if j.val+1 ≤ N then retract (iteratedDeriv (j.val+1) g (u:ℂ)) else 0⟩
def pilot (N d : ℕ) (y : ι→ℝ) (g : ℂ→Y) (u : ℝ) := (repilot N d g u).path y 1 0

lemma Curves.repilot (h : Curves m u φ y N) (d : ℕ) :
    Gaussian.Request.Receding (fun x => RealProfile.repilot N d (φ x) (u x)) y 0 m := by
  have hc : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨hc.continuousAt.tendsto.comp h.limit,tendsto_pi_nhds.mpr fun j => ?_,tendsto_const_nhds,.of_forall fun x => ?_⟩
  · simp only [RealProfile.repilot,Pi.zero_apply]
    split
    · exact hc.continuousAt.tendsto.comp (h.stops (j.val+1) (by omega) ‹_›)
    exact tendsto_const_nhds
  rw [Gaussian.Request.close,(RealProfile.repilot N d (φ x) (u x)).real_taylor rfl]
  simp [RealProfile.repilot]

variable {g : ℂ→ι→ℂ} {b : ℝ} {k d : ℕ} (hg : AnalyticAt ℂ g (b:ℂ))
    (hr : ∀ᶠ t:ℝ in 𝓝 b,lift (retract (g t)) = g t) (hd : N ≤ d)
local notation "U" => pilot N d y g b

include hg hr hd
theorem pilot_jet (hk : k ≤ N) : iteratedDeriv k U (b:ℂ) = iteratedDeriv k g (b:ℂ) := by
  let Q := repilot N d g b
  cases k with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact (Q.first y 1).trans hr.self_of_nhds
  | succ k =>
    unfold pilot
    rw [Gaussian.Request.complexJet]
    have ht := Q.jet y 1 one_ne_zero ⟨k,hk.trans hd⟩
    simp only [Q,repilot,Fin.val_castAdd,ofReal_re,ite_eq_left hk] at ht
    exact ht.trans (living_jet hg hr _)

theorem compare_jet (hk : k ≤ N) {H : ℂ × (ι→ℂ) → ℂ} (hH : AnalyticAt ℂ H (arc g b)) :
    iteratedDeriv k (H ∘ arc U) (b:ℂ) = iteratedDeriv k (H ∘ arc g) (b:ℂ) := by
  have hv : AnalyticAt ℂ U (b:ℂ) := (repilot N d g b).analytic y 1 0 _
  have ht (j) (hj : j ≤ N) := pilot_jet (y:=y) hg hr hd hj
  by_cases hz : k=0
  · subst k
    have he := ht 0 (Nat.zero_le _)
    simp only [iteratedDeriv_zero] at he ⊢
    simp only [comp_apply,arc,he]
  have he := DiscEstimate.arc_contact hv hg hH (Nat.pos_of_ne_zero hz)
    (fun j hj => ht j (hj.le.trans hk))
  rw [ht k hk,sub_self,show ((0:ℂ),(0:Y))=0 from rfl,map_zero] at he
  exact sub_eq_zero.mp he

end Hilbert16.Flags.RealProfile

