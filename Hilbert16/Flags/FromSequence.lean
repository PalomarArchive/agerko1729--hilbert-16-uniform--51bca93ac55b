module

public import Hilbert16.Flags.OuterBand
public import Hilbert16.Flags.Recovery
public import Hilbert16.Flags.GraphRank
public import Hilbert16.Flags.Stability

@[expose] public section

/-!
# From a sequence to the paths and buffered domains

The chart, subsequence, and triangular equations are fixed
before any finite request. The threshold then depends on the
request. The height variable in the path is translated by the
anchor, and the scale indices increase in order of size.
-/

open Function Filter Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

namespace Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)

structure Anchored (a : α) (δ B C A U ε : ℝ) : Prop where
  anchor : ∀ i, L.path a (L.ordinary a δ) i 0 = L.anchorLog i a
  rates : ∀ u, -B ≤ u → ∀ i, PointRate (L.realPath a (L.ordinary a δ) i) u ∧
    ∀ j < i, PointRate (L.realPath a (L.ordinary a δ) i - L.realPath a (L.ordinary a δ) j) u
  geometry : ∀ i K, K ∈ Icc 2 U → L.Geometry a (L.ordinary a δ) i B C A K ε
  band : ∀ i K, K ∈ Icc 2 U → ∀ m, L.pathBandGeometry a (L.ordinary a δ) i B A K m
  buffer : ∀ i K, K ∈ Icc 2 U → ∀ s ∈ closure (L.domain a (L.ordinary a δ) i B C A K),
    let b := L.ordinary a δ
    0 < L.realMargin a b i U s.re ∧
    A*(∑ j ∈ Finset.Iio i, L.scaleRe a b j s) + L.realMargin a b i U s.re ≤ L.scaleRe a b i s ∧
    ∀ j < i, Real.exp (L.realPath a b j s.re) / (L.realPath a b j s.re)^2 ≤ L.scaleRe a b j s

theorem anchored [l.NeBot] (B D U : ℝ) {C A ε : ℝ} (hc : Real.pi/2 < C) (ha : 0 ≤ A)
    (he : 0 < ε) :
    ∀ᶠ a in l, ∀ δ ∈ Icc 0 D, L.Anchored a δ B C A U ε := by
  obtain ⟨M,hM⟩ := L.ordinary_holo (B+1) D
  have hg := eventually_all.mpr (fun i => L.holomorphic_geometry i B M U hc ha he)
  have hb := eventually_all.mpr (fun i => L.forward_band_geometry i B M U ha)
  have hbuf := eventually_all.mpr (fun i => L.domain_buffer B M U hc ha i)
  filter_upwards [L.ordinary_anchor,hM,L.forward_rates (B+1) M,hg,hb,hbuf]
    with a he hM hr hg hb hbuf δ hd
  have h := hM δ hd
  exact ⟨he δ,fun u hu => hr _ h u (by linarith),fun i => hg i _ h,
    fun i => hb i _ h,fun i => hbuf i _ h⟩

end Layout

/-- The structural and holomorphic conclusions for an escaping input
sequence. No a priori chart or analytic path is assumed. -/
theorem exists_anchored_layout {ι : Type*} [Fintype ι] (a : ℕ → ι → ℝ) (i : ι)
    (hi : ¬ BddAbove (range (fun n => |a n i|))) :
    ∃ (σ : ℕ → ℕ) (f g : Frame (ι → ℝ)) (n : ℕ) (L : Layout g (map (a ∘ σ) atTop) n),
      StrictMono σ ∧ Tendsto (fun n => |a (σ n) i|) atTop atTop ∧
      f.Initial ∧ Frame.Reaches (map (a ∘ σ) atTop) f g ∧
      g.coords.card = Fintype.card ι ∧ (∀ x ∈ g.domain, Bijective (fderiv ℝ g.chart x)) ∧
      ∀ B D U C A ε : ℝ, Real.pi/2 < C → 0 ≤ A → 0 < ε →
        ∀ᶠ k : ℕ in atTop, ∀ δ ∈ Icc 0 D, L.Anchored (a (σ k)) δ B C A U ε := by
  obtain ⟨σ,f,g,hσ,he,hf,_,hne,_,hr,_,hs,hd,hcard,hreg⟩ := exists_saturated_chart a i hi
  obtain ⟨n,⟨L⟩⟩ := hr.valid.layout hs hd (hne.mono hr.scales)
  exact ⟨σ,f,g,n,L,hσ,he,hf,hr,hcard,hreg,fun B D U _ _ _ hc ha he =>
    L.anchored B D U hc ha he⟩

end Hilbert16.Flags
