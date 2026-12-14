module

public import Hilbert16.Realization.Moving.Flat
public import Hilbert16.Realization.Moving.Propagation

@[expose] public section

/-! A uniform finite budget for selecting a child at a left-clear
leaf. All-orders expansions of zero subtrees are still only
required on individual paths. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Expansion

variable {Y : Type} [Zero Y] (R : β → TestPath.Bands Y) {t M : ℝ} {I : Finset ℝ} {w : List ℝ}

def raw (R : β → TestPath.Bands Y) (w : List ℝ) (x : β × ℂ) := (R x.1).band w x.2

def child (R : β → TestPath.Bands Y) (w : List ℝ) (t : ℝ) := raw R (w ++ [t])

def Expands := ∀ᶠ x in m, (T.D x).Expands (R x)

def ZeroAt (w : List ℝ) := ∀ᶠ x in m, ∀ e, (R x).array (w ++ e) = 0

/-- Uniform subexponential transition and patch estimates,
including the fixed forward shift after normalization. -/
structure Patchable (i : Fin (n+1)) (F : β × ℂ → ℂ) : Prop where
  growth : ∀ k, ∀ᶠ ε in 𝓝[>] 0, Subexponential (T.points k (T.collar i ε)) (T.V i) F
  extend : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {G : β × ℂ → ℂ}, ε ∈ Ioc (0:ℝ) (1/4) → T.Regular i k (T.core i ε) G →
    Decays (T.points k (T.collar i ε)) (T.V i) (G-F) →
    T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F)

/-- The remainder, incoming estimates and earlier zero arrays
for the one transition support fixed across this family. -/
structure Budget (i : Fin (n+1)) (w : List ℝ) (t : ℝ) (I : Finset ℝ) : Prop where
  mem : t ∈ I
  remainder : ∃ M > t, ∀ᶠ ε in 𝓝[>] 0, Expansion.Estimate (T.points 0 (T.collar i ε))
    (fun x => (T.Z i x).re) ((T.collars i 0).remainder (raw R w) (child R w) I) M
  next : i ≠ 0 → ∀ s ∈ I, (∀ᶠ x in m, (R x).admissible (w ++ [s])) ∧
    T.Patchable i (child R w s)
  earlier : i ≠ 0 → ∀ s ∈ I, s < t → ZeroAt (m := m) R (w ++ [s])
  bounded : i = 0 → ∀ s ∈ I, ∀ᶠ ε in 𝓝[>] 0, ∃ X, ∀ᶠ x in T.points 0 (T.collar i ε),
    ‖child R w s x‖ ≤ Real.exp X
  zero : i = 0 → ∀ s ∈ I, s < t → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar i ε)] child R w s

lemma small_later (hl : k ≤ h) (hG : (T.collars i k).small G) : (T.collars i h).small G := by
  obtain ⟨c,hc,hG⟩ := hG
  refine ⟨c,hc,?_⟩
  filter_upwards [hG] with ε hG
  obtain ⟨K,hK⟩ := hG
  exact ⟨K,hK.filter_mono (T.later hl)⟩

lemma isolates_later (hl : k ≤ h) {F : ℝ → β × ℂ → ℂ} (hG : (T.collars i k).isolates G F t) :
    (T.collars i h).isolates G F t := by
  filter_upwards [hG] with ε hG
  obtain ⟨c,hc,K,hK⟩ := hG
  exact ⟨c,hc,K,hK.filter_mono (T.later hl)⟩

lemma subexponential [m.NeBot] (hi : i ≠ 0) (hG : T.Growth (prev i) k (T.rim i) G) :
    ∀ᶠ ε in 𝓝[>] 0, Subexponential (T.points k (T.collar i ε)) (T.V i) G := by
  obtain ⟨C,hC,K,_,hG⟩ := hG
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε he c hc
  have hh : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  let δ := c/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ c := by unfold δ; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht := (T.core_order (prev_lt hi) hh hd k).filter_mono (T.collar_core i k (TestPath.full he))
  refine ⟨K,?_⟩
  filter_upwards [hG.filter_mono (T.collar_rim hi k he),T.collar_size i k ε,ht] with x hg hv ht
  have hv' := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
  refine hg.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_left hv' (mul_nonneg hC hd.le),
    mul_le_mul_of_nonneg_right hδ hv.1]

lemma patchable [m.NeBot] (hi : i ≠ 0) (h : T.Regular (prev i) 0 (T.rim i) F) : T.Patchable i F :=
  ⟨fun k => T.subexponential hi (h.growth.restrict (T.later (Nat.zero_le k))),
    .of_forall fun _ _ _ he hg hs => T.patch_regular hi he hg (h.restrict (T.later (Nat.zero_le _))) hs⟩

variable {R T}

lemma Budget.transition (h : T.Budget R i w t I) (k : ℕ) :
    ∃ M > t, (T.collars i k).transition (raw R w) (child R w) I M := by
  obtain ⟨M,hM,hR⟩ := h.remainder
  refine ⟨M,hM,?_,fun b hb => ?_⟩
  · filter_upwards [hR] with ε hR
    obtain ⟨X,hX⟩ := hR
    exact ⟨X,hX.filter_mono (T.later (Nat.zero_le k))⟩
  by_cases hi : i = 0
  · filter_upwards [h.bounded hi _ hb] with ε hh c hc
    obtain ⟨X,hX⟩ := hh
    refine ⟨X,?_⟩
    filter_upwards [hX.filter_mono (T.later (Nat.zero_le k)),T.collar_size i k ε] with x hX hv
    change ‖_‖ ≤ Real.exp (X - -c * T.V i x)
    exact hX.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv.1]))
  exact (h.next hi _ hb).2.growth k

end Hilbert16.Flags.Layout.Moving
