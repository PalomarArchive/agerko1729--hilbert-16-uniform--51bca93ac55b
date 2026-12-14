module

public import Hilbert16.Expansion.Quasianalytic
public import Hilbert16.Gluing.Isolation

@[expose] public section

/-! The criterion needed to select the next coefficient.
The approximation may have been made with a different
exponential phase from the one used for normalization. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Expansion.Collars
variable {X : Type*} {K : Collars X} {S W : X → ℂ} {T : ℝ → X → ℂ} {a b M : ℝ} {I : Finset ℝ}


def Selects (K : Collars X) (S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ) (a : ℝ) :=
  ∀ b ∈ I,b ≤ a → (∀ d ∈ I,d < b → K.small (T d)) → K.isolates S T b

theorem Selects.of_transition (h : K.transition S T I M) (ht : a < M) : K.Selects S T I a :=
  fun _ hb hba => isolate h hb (hba.trans_lt ht)

def twist (K : Collars X) (W : X → ℂ) (T : ℝ → X → ℂ) (b : ℝ) :=
  weight (K.Z-W) b * T b

theorem twist_weight (b) : weight K.Z (-b) * K.twist W T b = weight W (-b) * T b := by
  unfold twist
  rw [← mul_assoc]
  congr 1
  ext x
  simp only [weight,Pi.mul_apply,Pi.sub_apply,← Complex.exp_add,Complex.ofReal_neg]
  congr 1; ring

structure Phase (K : Collars X) (W : X → ℂ) : Prop where
  large : ∀ᶠ ε in 𝓝[>] 0,Tendsto K.V (K.points ε) atTop
  near : ∀ᶠ ε in 𝓝[>] 0,Decays (K.points ε) K.V (K.Z-W)

variable (h : K.Phase W)
include h

theorem Phase.factor (b : ℝ) : ∀ᶠ ε in 𝓝[>] 0, Estimate (K.points ε) K.V (weight (K.Z-W) b) 0 ∧
    Decays (K.points ε) K.V (weight (K.Z-W) b - 1) := by
  filter_upwards [h.large,h.near] with ε hv he
  have hm : Decays (K.points ε) K.V ((fun _ => (b:ℂ)) * (K.Z-W)) := by
    rw [mul_comm]
    exact he.mul_subexponential (Bounded.subexp ⟨‖(b:ℂ)‖,.of_forall fun _ => le_rfl⟩ (hv.eventually_ge_atTop 0))
  have ht : Decays (K.points ε) K.V (weight (K.Z-W) b - 1) := hm.exp_sub_one hv
  have ht' : Approaches (K.points ε) (weight (K.Z-W) b) 1 := ht.tendsto hv
  obtain ⟨C,hC⟩ := ht'.bounded ⟨1,.of_forall fun x => by simp⟩
  refine ⟨⟨C,hC.mono fun x hc => hc.trans ?_⟩,ht⟩
  rw [zero_mul,sub_zero]
  linarith [Real.add_one_le_exp C]

end Hilbert16.Expansion.Collars
