module

public import Hilbert16.Dynamic.Shape
public import Hilbert16.Dynamic.Slab

@[expose] public section

/-! Geometry of a single test, chosen before any of the
finite transition budgets in the quasianalyticity argument. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {M A B U p : ℝ} {N : ℕ}

/-- The defect supports allowed on a working scale. The parameter
r is both a lower bound on the angular margins and a rate of decay. -/
inductive Damped (A B U r : ℝ) (i : Fin (n+1)) (z : ℂ) : ℂ → Prop
  | zero : Damped A B U r i z 0
  | junction (k : Fin (n+1)) (inner : i < k) (sector : L.FirstSector a b B 2 k z)
      (collar : L.rate a b k z.re * L.cosine a b k z ≤ 1)
      {v} (bound : ‖v‖ ≤ Real.exp (-r * L.junctionWeight a b k z.re)) : Damped A B U r i z v
  | cutoff (k j : Fin (n+1)) (s : Option (Fin (n+1))) (inner : i ≤ k)
      (sector : L.FirstSector a b B 2 k z)
      (dep : L.dep j) (order : k < j) (lead : L.child j ≤ k) (secondary : ∀ h ∈ s, h ≤ k)
      (buffer : ∃ t ∈ Icc 2 U, 0 ≤ (L.sideFn a b k A t z).re)
      (margin : i < k → r ≤ L.rate a b k z.re * L.cosine a b k z)
      {v} (bound : ‖v‖ ≤ Real.exp (-r * L.cutoffWeight a b j s z)) : Damped A B U r i z v

/-- Geometry when the original backgrounds are holomorphic. -/
structure Still (M A B p : ℝ) (P Q : CauchyGreen.Band) (i : Fin (n+1)) : Prop where
  geo : L.Geometry a b i B 2 A p 1
  inner : P.D = P.O
  zero : P.δ = 0
  slab : L.SlabData a b i Q.O (L.path a b i) (-B) (extent M)
  deriv : ∀ z ∈ L.angularStrip a b i B 2, ‖deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re

/-- Geometry and defects for a smooth background. The large-slope proxy
can be chosen independently of the adjusted side and scale. -/
structure MotionData (M A B U p : ℝ) (P Q : CauchyGreen.Band) (i : Fin (n+1)) (r : ℝ) : Prop where
  shape : L.ShapeGeometry a b i B 2 A p 1
  sectorial : ∀ z ∈ P.W, L.FirstSector a b B 2 i z
  wide : ∃ ψ, L.SlabData a b i Q.O ψ (-B) (extent M)
  derivative : ∀ z ∈ L.angularStrip a b i B 2, ∀ w : ℂ, ‖w‖ = 1 →
    ‖fderiv ℝ (L.path a b i) z w‖ ≤ 2 * L.rate a b i z.re
  buffer : ∀ z ∈ P.W, ∃ t ∈ Icc 2 U, 0 ≤ (L.sideFn a b i A t z).re
  damping : r ∈ Icc (0:ℝ) 1
  defect : 0 < r → ∀ z ∈ P.W, ∀ j ≤ i, L.Damped a b A B U r i z (CauchyGreen.dbar (L.path a b j) z)

/-- The side exponent p specifies the working domain. The interval
[2,U] also covers the exponents occurring in the cutoff defects. -/
structure TestPath (A B U p : ℝ) (drift : Option ℝ := none) where
  M : ℝ
  N : ℕ
  fixed : L.Fixed M
  leading : M ≤ A
  exponent : p ∈ Icc 2 U
  order : U+1 < (N:ℝ)
  rates : ∀ i u, -B ≤ u → PointRate (L.realPath a b i) u
  gaps : ∀ i j, j < i → ∀ u, -B ≤ u → PointRate (L.realPath a b i - L.realPath a b j) u
  along : ∀ i, i ≠ 0 → L.Along a b M A B 2 U 1 N i 0
  ray : ∀ i (u : ℝ), -B ≤ u → L.path a b i u = L.realPath a b i u
  band : Fin (n+1) → CauchyGreen.Band
  log : ∀ i, (band i).f = L.path a b i
  side : ∀ i, (band i).L = L.sideFn a b i A p
  outer : ∀ i, (band i).O = envelope (-B) (L.rate a b i)
  left : ∀ i, (band i).b = -B
  level : ∀ i, (band i).v = L.sideLevel a b i A p
  strip : ∀ i z, L.FirstSector a b B 2 i z → L.Strip M U 1 N i z.im
    (fun k => L.realPath a b k z.re) (fun k => L.rate a b k z.re)
    (fun k => L.path a b k z) (fun k e => (L.sideFn a b k A e z).re)
  status : ∀ i, match drift with
    | none => L.Still a b M A B p (band i) (band (prev i)) i
    | some r => L.MotionData a b M A B U p (band i) (band (prev i)) i r

/-- With zero rate the path supplies the geometry only. In that
case a regular exponential normalization must be supplied separately. -/
class Driven (drift : Option ℝ) : Prop where
  pos : 0 < drift.getD 1

instance : Driven none := ⟨one_pos⟩

abbrev Dynamic (A B U p r : ℝ) := L.TestPath a b A B U p (some r)

namespace TestPath

variable {L a b} (D : L.TestPath a b A B U p) (i : Fin (n+1))

include D in
lemma geo : L.Geometry a b i B 2 A p 1 := (D.status i).geo
lemma inner : (D.band i).D = (D.band i).O := (D.status i).inner
lemma zero : (D.band i).δ = 0 := (D.status i).zero
lemma slab : L.SlabData a b i (D.band (prev i)).O (L.path a b i) (-B) (extent D.M) := (D.status i).slab
include D in
lemma deriv : ∀ z ∈ L.angularStrip a b i B 2, ‖_root_.deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re :=
  (D.status i).deriv

lemma motion {drift : Option ℝ} (T : L.TestPath a b A B U p drift) (j) :
    L.MotionData a b T.M A B U p (T.band j) (T.band (prev j)) j (drift.getD 1) := by
  cases drift with
  | some r => exact T.status j
  | none =>
    have hs (z : ℂ) (hz : z ∈ (T.band j).W) : z ∈ closedRegion B (L.sideLevel a b j A p) := by
      unfold CauchyGreen.Band.W CauchyGreen.widened at hz
      simp only [T.level,T.left,T.zero,zero_div,add_zero] at hz
      exact hz
    have hg (z : ℂ) (hz : z ∈ L.angularStrip a b j B 2) : DifferentiableAt ℂ (L.path a b j) z := by
      have h := ((T.geo j).strip z.re (by linarith [hz.1]) z.im hz.2).2 j le_rfl
      rw [point_re_im] at h
      exact h.differentiableAt
    refine ⟨(T.geo j).shape,?_,⟨_,T.slab j⟩,?_,?_,⟨zero_le_one,le_rfl⟩,?_⟩
    · intro z hz
      obtain ⟨hh,hp,_⟩ := (T.geo j).closed_sector (hs z hz)
      exact ⟨hh.1,(le_div_iff₀ ((T.geo j).at_height hh.1).turn.rate).mp hh.2,hp.le⟩
    · intro z hz w hw
      rw [((hg z hz).hasFDerivAt.restrictScalars ℝ).fderiv]
      change ‖fderiv ℂ (L.path a b j) z w‖ ≤ _
      rw [fderiv_eq_deriv_mul,norm_mul,hw,mul_one]
      exact T.deriv j z hz
    · exact fun z hz => ⟨p,T.exponent,((T.geo j).closed_sector (hs z hz)).2.2⟩
    intro _ z hz k hk
    have ht := ((T.geo j).closed_sector (hs z hz)).1
    have he := ((T.geo j).strip z.re (by linarith [ht.1]) z.im ht.2).2 k hk
    rw [point_re_im] at he
    rw [CauchyGreen.dbar_eq_zero he.differentiableAt]
    exact .zero

lemma shape {drift : Option ℝ} (T : L.TestPath a b A B U p drift) (j) :
    L.ShapeGeometry a b j B 2 A p 1 := (T.motion j).shape

end TestPath

variable {L a b}

lemma Holo.on_smaller {B' Y : ℝ} (h : L.Holo B Y b) (hB : B' ≤ B) : L.Holo B' Y b := by
  have hs : window B' ⊆ window B := fun _ hz => ⟨by linarith [hz.1],hz.2⟩
  exact ⟨fun _ hz => h.analytic _ (hs hz),fun _ hz => h.symmetric _ (hs hz),
    fun _ hz => h.bounded _ (hs hz),fun _ hz => h.rate _ (hs hz)⟩

lemma forward_deriv [l.NeBot] (L : Layout f l n) (B Y : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B Y b → ∀ z ∈ L.angularStrip a b i B 2,
      ‖deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re := by
  obtain ⟨_,_,he⟩ := L.forward_estimate B Y 2 1 (show i ≤ i from le_rfl)
  filter_upwards [he 1 one_pos] with a h b hb z hz
  have ht := h b hb z hz
  have hd : 0 ≤ L.rate a b i z.re := by linarith [ht.speed,ht.large]
  have hh := norm_sub_norm_le (deriv (L.path a b i) z) (L.rate a b i z.re : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hd] at hh
  linarith [ht.derivative]

/-- One anchor works for every scale and every allowed working exponent. -/
theorem Fixed.testPath_common [l.NeBot] (H : L.Fixed M) (ha : M ≤ A) (B U Y : ℝ) (hN : U+1 < (N:ℝ)) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U, ∃ D : L.TestPath a b A B U p,
      D.M = M ∧ D.N = N := by
  classical
  have hA := H.pos.le.trans ha
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have ht : ∀ᶠ a in l, ∀ i : Fin (n+1), i ≠ 0 → ∀ b, L.Holo B Y b → L.Along a b M A B 2 U 1 N i 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (H.along hi ha hN one_pos).mono fun _ hh _ => hh
  filter_upwards [ht,L.forward_rates B Y,eventually_all.mpr (L.forward_deriv B Y),
    eventually_all.mpr (fun i => L.holomorphic_geometry i B Y U hc hA one_pos),
    eventually_all.mpr (fun i => L.holomorphic_band i B Y U hA 1 le_rfl),
    eventually_all.mpr (fun i => L.forward_slab B Y i (extent_pos M)),
    eventually_all.mpr (H.forward_strip (B := B) (Y := Y) (C := 2) ha hN one_pos)]
    with a ht hr hd hg hP hw hs b hb p hp
  have hb' := hb.on_smaller (show B ≤ B+1 by linarith)
  choose P hf hL ho hD horder hleft hzero hv hm hsector using fun i => hP i b hb p hp
  refine ⟨⟨M,N,H,ha,hp,hN,fun i u hu => (hr b hb' u hu i).1,
    fun i j hj u hu => (hr b hb' u hu i).2 _ hj,fun i hi => ht i hi b hb',
    fun i u hu => L.path_real _ (hb'.real (real_mem_window hu)) i,
    P,hf,hL,ho,hleft,hv,?_,fun i => ⟨hg i b hb p hp,hD i,hzero i,(ho _).symm ▸ hw i b hb,hd i b hb'⟩⟩,rfl,rfl⟩
  intro i z hz
  have hp := (hg i b hb p hp).at_height hz.1
  have he := hs i b hb' _ hz.1 _ ((le_div_iff₀ hp.turn.rate).mpr hz.2.1) (by
    simpa only [phase,point_re_im] using hz.2.2)
  simpa only [sideRe,point_re_im] using he

theorem Fixed.testPath [l.NeBot] (H : L.Fixed M) (ha : M ≤ A) (B U Y : ℝ) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U, Nonempty (L.TestPath a b A B U p) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  filter_upwards [H.testPath_common ha B U Y hN] with a h b hb p hp
  obtain ⟨D,_,_⟩ := h b hb p hp
  exact ⟨D⟩

end Hilbert16.Flags.Layout
