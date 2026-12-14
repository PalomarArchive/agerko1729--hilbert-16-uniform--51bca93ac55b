module

public import Hilbert16.Flags.Drifting.MaskBound
public import Hilbert16.Flags.Drifting.Decay

@[expose] public section

/-! Bounding the density jets in the Cauchy-Green adjustment. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p q r : ℝ} {k : ℕ}

lemma JetProfile.survives (h : L.JetProfile a b i A p q k z) {J : ℝ}
    (hd : L.DriftDecay a b A B U q r) (hg : L.DefectReserve a b A B U r J i)
    (hk : (k:ℝ) ≤ J) (hz : L.FirstSector a b B 2 i z)
    (hs : 0 ≤ (L.sideFn a b i A q z).re) (ht : 0 ≤ L.realPath a b i z.re)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    let F := L.objectAt a b i A p q o
    L.Damped a b A B U (r/2) i z (dbar F z) ∧
      jetNorm (dbar F) z ≤ Real.exp (-(J*L.realPath a b i z.re)) := by
  let F := L.objectAt a b i A p q o
  have he : jetNorm (dbar F) z ≤ Real.exp (J*L.realPath a b i z.re)*‖(L.baseJet b i z : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ L.baseJet b i z from L.biggest_nonneg _ _)]
    refine (h o).error.trans (mul_le_mul_of_nonneg_right ?_ (L.biggest_nonneg _ _))
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk ht)
  have hh := hg z hz _ (hd.base hz hs)
  have heq : ‖(jetNorm (dbar F) z : ℂ)‖ = jetNorm (dbar F) z := by
    rw [Complex.norm_real,Real.norm_of_nonneg (jetNorm_nonneg _ _)]
  exact ⟨(hh _ ((val_le_jetNorm _ _).trans he)).1,heq.symm.le.trans (hh _ (heq.le.trans he)).2⟩

def productCost (k : ℕ) : ℝ := 2*((k:ℝ)+1)+2

lemma absorb_product {C K F u : ℝ} (hK : 0 < K) (hC : C/K ≤ Real.exp F) (hu : u ≤ F) (k : ℕ) :
    C*(Real.exp F ^ (k+1))^2 * Real.exp (-(productCost k*F)) ≤ K*Real.exp (-u) := by
  have hc := (div_le_iff₀ hK).mp hC
  calc
    _ ≤ Real.exp F*K * (Real.exp F ^ (k+1))^2 * Real.exp (-(productCost k*F)) := by gcongr
    _ = K*Real.exp (-F) := by
      rw [mul_comm (Real.exp F) K, mul_assoc K, mul_assoc K,← pow_mul,← Real.exp_nat_mul,
        ← Real.exp_add,← Real.exp_add]
      unfold productCost
      push_cast
      ring_nf
    _ ≤ _ := by gcongr

def DensityBound (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1))
    (B A q K : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ L.bandOuter a b i B, ∃ X Y : ℝ, X*Y ≤ K*Real.exp (-z.re) ∧
    (∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ X) ∧
    (∀ k ≤ 1, ‖iteratedFDeriv ℝ k (dbar F) z‖ ≤ Y)

lemma mask_product {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (h : L.BandScope a b i B A q)
    (hd : L.DriftDecay a b A (B+1) U q r)
    (hg : L.DefectReserve a b A (B+1) U r (productCost k) i)
    (hprof : ∀ z ∈ L.angularStrip a b i (B+1) 2,L.JetProfile a b i A p q k z)
    (hlarge : ∀ u, -(B+1) ≤ u → max (max 2 (C/K)) u ≤ L.realPath a b i u)
    (hm : ∀ z ∈ L.bandOuter a b i B, ∀ H : ℝ, 2 ≤ H → jetNorm (L.sideFn a b i A q) z ≤ H →
      ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ C*H^2)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    L.DensityBound a b i B A q K (L.objectAt a b i A p q o) := by
  intro z hz
  let F := L.objectAt a b i A p q o
  let x := L.realPath a b i z.re
  let t := Real.exp x
  rcases lt_or_ge (L.flank a b i A q z) 0 with hs|hs
  · refine ⟨0,jetNorm (dbar F) z,by rw [zero_mul]; positivity,?_,iterated_le_jetNorm _ _⟩
    intro j _
    rw [((h.mask_vanish hz hs).iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  have hz' := envelope_closed hz
  have hv : L.FirstSector a b (B+1) 2 i z :=
    ⟨hz'.1,(le_div_iff₀ (h.interval _ hz'.1).turn.rate).mp hz'.2,(h.sector hz' hs).1.le⟩
  obtain ⟨hh,hu⟩ := max_le_iff.mp (hlarge _ hv.1)
  obtain ⟨ht,hc⟩ := max_le_iff.mp hh
  have he : x ≤ t := by linarith [Real.add_one_le_exp x]
  have ht' := ht.trans he
  have hh := hprof _ hz'
  have hp := (hh.survives hd hg (by unfold productCost; linarith [Nat.cast_nonneg (α := ℝ) k])
    hv hs (by linarith) o).2
  have hb : jetNorm (L.sideFn a b i A q) z ≤ t^(k+1) :=
    (hh (.inr (some false))).regular.trans (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨C*(t^(k+1))^2,jetNorm (dbar F) z,?_,
    hm z hz _ (ht'.trans (le_self_pow₀ (by linarith) (by omega))) hb,iterated_le_jetNorm _ _⟩
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (absorb_product hK (hc.trans he) hu k)

end Hilbert16.Flags.Layout
