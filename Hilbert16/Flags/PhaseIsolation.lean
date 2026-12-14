module

public import Hilbert16.Flags.PhaseBounded

@[expose] public section

/-! The normalization and coefficient extraction may use a
bandwise phase. Bounded closeness to the phase of the
collar preserves exponent gaps at every finite budget. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Expansion.Collars
variable {X : Type*} {K : Collars X} {S W : X → ℂ} {T : ℝ → X → ℂ} {a b M : ℝ} {I : Finset ℝ}


theorem Comparable.picks (h : K.Comparable W)
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) (errorAt W S T I) M)
    (ht : ∀ b ∈ I,∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) (ha : a < M) :
    K.Picks W S T I a := by
  intro b hb hb' hs
  have hh := isolate (h.transition he ht) hb (hb'.trans_lt ha) (fun d hd hd' => h.small (hs d hd hd'))
  have hx : weight W b * S - T b = weight (K.Z-W) (-b) * (weight K.Z b * S - K.twist W T b) := by
    unfold twist
    rw [mul_sub,← mul_assoc,← mul_assoc,weight_mul,neg_add_cancel]
    have he : weight (K.Z-W) 0 = 1 := by ext; simp [weight]
    rw [he,one_mul]
    congr 2
    ext x
    simp only [weight,Pi.mul_apply,Pi.sub_apply,Complex.ofReal_neg,← Complex.exp_add]
    congr 1; ring
  filter_upwards [hh,h (-b)] with ε hd hg
  rw [hx]
  obtain ⟨c,hc,hd⟩ := hd
  exact ⟨_,by simpa using hc,hg.mul hd⟩

theorem Phase.normalizes (h : K.Phase W) (hi : K.IsolatedAt W S T b)
    (ht : ∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) : K.isolates S T b := by
  filter_upwards [hi,h.near,h.large,ht] with ε hi hn hv ht
  have he : Decays (K.points ε) K.V ((fun x => (b:ℂ)*K.Z x) - (fun x => (b:ℂ)*W x)) := by
    have hx : (fun x => (b:ℂ)*K.Z x) - (fun x => (b:ℂ)*W x) = (K.Z-W)*(fun _ => (b:ℂ)) := by
      ext; simp only [Pi.sub_apply,Pi.mul_apply]; ring
    rw [hx]
    exact hn.mul_subexponential (Bounded.subexp ⟨‖(b:ℂ)‖,.of_forall fun _ => le_rfl⟩ (hv.eventually_ge_atTop 0))
  exact Decays.correct_exponent hv hi he ht

theorem Phase.selects (h : K.Phase W)
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) (errorAt W S T I) M)
    (ht : ∀ b ∈ I,∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) (ha : a < M) :
    K.Selects S T I a := by
  intro b hb hb' hs
  exact h.normalizes (h.comparable.picks he ht ha b hb hb' hs) (ht b hb)


end Hilbert16.Expansion.Collars
