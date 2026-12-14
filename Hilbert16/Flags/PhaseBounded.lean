module

public import Hilbert16.Flags.PhaseSelection

@[expose] public section

/-! When both the expansion and normalization use the
same band phase, bounded closeness to the geometric
phase suffices. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Expansion.Collars
variable {X : Type*} {K : Collars X} {S W : X → ℂ} {T : ℝ → X → ℂ} {a b M : ℝ} {I : Finset ℝ}


def IsolatedAt (K : Collars X) (W S : X → ℂ) (T : ℝ → X → ℂ) (a : ℝ) :=
  ∀ᶠ ε in 𝓝[>] 0,Decays (K.points ε) K.V (weight W a * S - T a)

def Picks (K : Collars X) (W S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ) (a : ℝ) :=
  ∀ b ∈ I,b ≤ a → (∀ d ∈ I,d < b → K.small (T d)) → K.IsolatedAt W S T b

theorem Picks.ordered (h : K.Picks W S T I a) (ha : a ∈ I)
    (step : ∀ b ∈ I,b < a → K.IsolatedAt W S T b → K.small (T b)) : K.IsolatedAt W S T a := by
  let J := (I : Set ℝ) ∩ Iic a
  have ht : J.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine ht.induction (P := K.IsolatedAt W S T) ⟨ha,le_refl a⟩ ?_
  intro b hb ih
  apply h b hb.1 hb.2
  intro d hd hdb
  have hda := hdb.trans_le hb.2
  exact step d hd hda (ih d ⟨hd,hda.le⟩ hdb)

def Comparable (K : Collars X) (W : X → ℂ) :=
  ∀ b : ℝ,∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) K.V (weight (K.Z-W) b) 0

theorem Phase.comparable (h : K.Phase W) : K.Comparable W :=
  fun b => (h.factor b).mono fun _ h => h.1

theorem comparable_of_bounded (h : ∀ᶠ ε in 𝓝[>] 0,Bounded (K.points ε) (K.Z-W)) : K.Comparable W := by
  intro b
  filter_upwards [h] with ε he
  obtain ⟨C,hC⟩ := he
  refine ⟨|b| * C,?_⟩
  filter_upwards [hC] with x hx
  rw [norm_weight,Real.exp_le_exp,zero_mul,sub_zero]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hx) (abs_nonneg _)

variable (h : K.Comparable W)
include h

theorem Comparable.adjust {G : X → ℂ}
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) G M) :
    ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (K.Z x).re) G M := by
  filter_upwards [he,h M] with ε hh ht
  obtain ⟨A,hA⟩ := hh
  obtain ⟨B,hB⟩ := ht
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with x hx hb
  rw [norm_weight,Real.exp_le_exp,Pi.sub_apply,Complex.sub_re] at hb
  exact hx.trans (Real.exp_le_exp.mpr (by linarith))

theorem Comparable.small (he : K.small (T b)) : K.small (K.twist W T b) := by
  obtain ⟨c,hc,hq⟩ := he
  refine ⟨c,hc,?_⟩
  filter_upwards [h b,hq] with ε hh ht
  simpa only [twist,zero_add] using hh.mul ht

def errorAt (W S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ) := S - ∑ b ∈ I,weight W (-b) * T b

theorem Comparable.transition
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) (errorAt W S T I) M)
    (ht : ∀ b ∈ I,∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) :
    K.transition S (K.twist W T) I M := by
  refine ⟨?_,fun b hb => ?_⟩
  · simpa only [remainder,twist_weight,errorAt] using h.adjust he
  filter_upwards [ht _ hb,h b] with ε hh hv d hd
  simpa only [twist,zero_add] using hv.mul (hh d hd)


end Hilbert16.Expansion.Collars
