module

public import Hilbert16.Flags.Holomorphic
public import Hilbert16.Flags.UniformRate

@[expose] public section

/-! Smooth backgrounds on a strip whose width is measured
at the slowest scale. Only the germ on the seam is holomorphic. -/

noncomputable section
open Filter Asymptotics Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (B W Y : ℝ) {i : Fin (n+1)}

def driftWindow : Set ℂ := {z | -B-1 < z.re ∧ |z.im| * L.rate a b 0 z.re ≤ W}

structure Drifting : Prop where
  positive : 0 < W
  seam : ∀ u : ℝ, -B-1 < u → ∀ j, L.dep j → AnalyticAt ℂ (b j) u
  symmetric : ∀ z ∈ L.driftWindow a b B W, ∀ j, L.dep j → b j (conj z) = conj (b j z)
  smooth : ∀ z ∈ L.driftWindow a b B W, ∀ j, L.dep j → ContDiffAt ℝ 2 (b j) z
  size : ∀ z ∈ L.driftWindow a b B W, ∀ j, L.dep j → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (b j) z‖ ≤ Y

namespace Drifting
variable {L a b B W Y} {z : ℂ} {u : ℝ} (h : L.Drifting a b B W Y)
include h

lemma restrict {B' : ℝ} (hB : B' ≤ B) : L.Drifting a b B' W Y := by
  have hs : L.driftWindow a b B' W ⊆ L.driftWindow a b B W := fun _ hz => ⟨by linarith [hz.1],hz.2⟩
  exact ⟨h.positive,fun u hu => h.seam u (by linarith),
    fun _ hz => h.symmetric _ (hs hz),fun _ hz => h.smooth _ (hs hz),fun _ hz => h.size _ (hs hz)⟩

lemma mem (hu : -B-1 < u) : (u:ℂ) ∈ L.driftWindow a b B W :=
  ⟨hu,by simpa using h.positive.le⟩

lemma real (hu : -B-1 < u) (i) (hi : L.dep i) : (b i u).im = 0 := by
  have he := congrArg Complex.im (h.symmetric _ (h.mem hu) i hi)
  rw [conj_ofReal,conj_im] at he
  linarith

lemma bounded (z : ℂ) (hz : z ∈ L.driftWindow a b B W) (i) (hi : L.dep i) : ‖b i z‖ ≤ Y := by
  simpa only [norm_iteratedFDeriv_zero] using h.size z hz i hi 0 (by norm_num)

lemma derivative (hz : z ∈ L.driftWindow a b B W) (hi : L.dep i) (w : ℂ) (hw : ‖w‖=1) :
    ‖fderiv ℝ (b i) z w‖ ≤ Y := by
  have he := (fderiv ℝ (b i) z).le_opNorm w
  rw [hw,mul_one] at he
  exact he.trans (by simpa only [norm_iteratedFDeriv_one] using h.size z hz i hi 1 (by norm_num))

lemma line (hu : -B-1 < u) (hi : L.dep i) :
    HasDerivAt (fun v : ℝ => (b i v).re) (fderiv ℝ (b i) u 1).re u := by
  have he := (h.smooth _ (h.mem hu) i hi).differentiableAt (by norm_num)
  have hs := he.hasFDerivAt.comp_hasDerivAt u (ofRealCLM.hasFDerivAt (x := u)).hasDerivAt
  exact reCLM.hasFDerivAt.comp_hasDerivAt _ hs

end Drifting

abbrev DriftPacket := Σ a : α, {b // L.Drifting a b B W Y} × Ici (-B)
abbrev driftPackets : Filter (L.DriftPacket B W Y) := comap Sigma.fst l

variable {B W Y}
theorem driftPackets_iff {P : L.DriftPacket B W Y → Prop} :
    (∀ᶠ p in L.driftPackets B W Y, P p) ↔
      ∀ᶠ a in l, ∀ b (h : L.Drifting a b B W Y) u (hu : -B ≤ u), P ⟨a,⟨b,h⟩,⟨u,hu⟩⟩ := by
  rw [driftPackets, eventually_comap]
  constructor
  · exact fun h => h.mono fun a ha b hb u hu => ha ⟨a,⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  intro h
  filter_upwards [h] with a ha
  rintro ⟨a',⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  exact ha b hb u hu

lemma drift_lower (p : L.DriftPacket B W Y) : -B-1 < p.2.2.val := (sub_lt_self _ one_pos).trans_le p.2.2.2

def driftRay (B W Y : ℝ) : L.Ray (L.driftPackets B W Y) where
  anchor p := p.1
  far := .inl tendsto_comap
  height p := p.2.2.1
  backstep := B
  lower := Eventually.of_forall fun p => p.2.2.2
  test p := p.2.1.1
  real p := p.2.1.2.real (L.drift_lower p)
  bounded i hi := by
    refine IsBigO.of_bound Y (Eventually.of_forall fun p => ?_)
    rw [norm_one, mul_one]
    exact (abs_re_le_norm _).trans (p.2.1.2.bounded _ (p.2.1.2.mem (L.drift_lower p)) i hi)

theorem drift_smooth (B W Y : ℝ) : (L.driftRay B W Y).Smooth := by
  let R := L.driftRay B W Y
  have hd : ∀ p : L.DriftPacket B W Y, ∀ i, L.dep i →
      HasDerivAt (R.bgFn i p) (fderiv ℝ (R.test p i) (R.height p) 1).re (R.height p) :=
    fun p i hi => p.2.1.2.line (L.drift_lower p) hi
  refine ⟨Eventually.of_forall fun p => ?_,
    Eventually.of_forall fun p i hi => (hd _ _ hi).differentiableAt, fun i hi => ?_⟩
  · exact (eventually_gt_nhds (L.drift_lower p)).mono fun u hu => p.2.1.2.real hu
  refine IsBigO.of_bound Y (Eventually.of_forall fun p => ?_)
  rw [Ray.bgD, (hd p i hi).deriv, norm_one, mul_one]
  exact (abs_re_le_norm _).trans (p.2.1.2.derivative (p.2.1.2.mem (L.drift_lower p)) hi _ norm_one)
end Hilbert16.Flags.Layout
