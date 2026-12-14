module

public import Hilbert16.Flags.RadialTests
public import Hilbert16.Flags.RegularNull

@[expose] public section

/-! Real sampling after an arbitrary finite shift. The exposed
ordinary slot is holomorphic throughout the terminal zone. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {D' : Tree D.n Y (D.n+1)} {g : Bool → Y → ℂ} {v : Exponent (D.n+1)} {d : ℕ}
  {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}

local notation "Z" => B.X × B.Y
local notation "J" => ρ '' O
local notation "b" => incline B.Y B.b
local notation "ζ" => G.W.Z (Fin.last D.n)

structure ReadSeam (D' : Tree D.n Y (D.n+1)) (ρ : ComplexSpace B.Y → Y) (O : Set (ComplexSpace B.Y))
    (d : ℕ) (u : Exponent (D.n+1)) (a : Z → ℂ) where
  S : Survey (D:=D) B.blurred (ρ '' O) D'
  time : Z → ℝ
  late : ∀ᶠ x in B.blurred, S.family.stage d x ≤ time x
  nonneg : ∀ᶠ x in B.blurred, 0 ≤ time x
  ord : Z × ℂ → ComplexSpace B.Y
  base : Tendsto ord (S.family.points 0 (S.family.zone 0)) (𝓝 b)
  hol : ∀ᶠ x in S.family.points 0 (S.family.zone 0),AnalyticAt ℂ (fun z => ord (x.1,z)) x.2
  ends : ∀ᶠ x in S.family.points 0 (S.family.zone 0),(S.X 0 x).2 = ρ (ord x)
  ordinary : ∀ᶠ x in B.blurred,ord (x,time x) = incline B.Y x.2
  scale : ∀ᶠ x in B.blurred,S.family.Z 0 (x,time x) = (ζ x:ℂ)
  reads : ∀ᶠ x in B.blurred,Moving.surveyed S.W S.X D' u (x,time x) = a x
  ray : ∀ᶠ x in B.blurred,AnalyticOnNhd ℝ (fun t : ℝ => D'.root (S.X (D.n+1) (x,t))) (Ici 0)

variable {G} {a : B.X × B.Y → ℂ} (s : G.ReadSeam D' ρ O d v a)
include s
theorem ReadSeam.null (hz : D'.Null J) : a =ᶠ[B.blurred] 0 := by
  filter_upwards [s.S.valid.null_real hz s.ray,s.reads,s.nonneg] with x hx hr hn
  rw [← hr,Moving.surveyed,Pi.mul_apply,comp_apply,hx (s.time x) hn,mul_zero,Pi.zero_apply]

theorem ReadSeam.precise (h : RadialTests ρ O D') (hv : Tree.Lead J D' v g d)
    (hg : ∀ σ,AnalyticOnNhd ℂ (g σ) J) :
    ∀ᶠ x in B.blurred,‖a x - g true (ρ (incline B.Y x.2))‖ ≤ (ζ x)⁻¹ := by
  have := s.S.ne
  have : B.blurred.NeBot := (B.hits.mono_right B.ranges_le_blurred).neBot
  let u := g true ∘ ρ
  have hb := mem_of_mem_nhds h.near
  have ha : AnalyticAt ℂ u b := (hg true _ (mem_image_of_mem _ hb)).comp (h.analytic _ hb)
  have hu := Moving.regular_germ s.base s.hol ha.neg
  have he (σ) : ∀ᶠ x in s.S.family.points 0 (s.S.family.zone 0),g σ (s.S.X 0 x).2 = (u ∘ s.ord) x := by
    filter_upwards [s.ends,s.base.eventually h.near] with x hx hy
    rw [hx]
    cases σ
    · exact h.agreement hv hg (mem_image_of_mem _ hy)
    rfl
  have ht := s.S.valid.accurate (F:=u ∘ s.ord) hv hu he s.late
  filter_upwards [ht,s.reads,s.scale,s.ordinary,(G.terminal_blur B.b).eventually_ge_atTop 0] with x ht hr hz he hp
  rw [hr,hz,Complex.norm_real,Real.norm_of_nonneg hp,comp_apply,he] at ht
  exact ht

end Hilbert16.Insertion.StateGraph

