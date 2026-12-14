module

public import Hilbert16.Elimination.Box

@[expose] public section

/-!
# Detection of order by real targets (§§8.50, 8.67)

If every ordinary target has limit zero, a leading factor
bounded away from zero would force its leading coefficient
germ to vanish. It is essential to vary the target.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)

def Small (F : B.Scalar) : Prop :=
  ∀ᶠ y in 𝓝 B.b, Tendsto F (B.free ×ˢ 𝓝 y) (𝓝 0)

def Away (F : B.Scalar) : Prop :=
  ∃ᶠ y in 𝓝 B.b, ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in B.free ×ˢ 𝓝 y, c ≤ |F q|

/-- An actual leading term on ordinary boxes. The factor can
have either sign, and it can depend on the ordinary inputs. -/
structure Leading (F : B.Scalar) where
  monomial : B.Scalar
  normalized : B.Scalar
  coeff : B.Y → ℝ
  analytic : AnalyticAt ℝ coeff B.b
  nonzero : ¬ coeff =ᶠ[𝓝 B.b] 0
  factors : ∀ᶠ q in B.ranges, F q = monomial q * normalized q
  limit : ∀ᶠ y in 𝓝 B.b, Tendsto normalized (B.free ×ˢ 𝓝 y) (𝓝 (coeff y))
  order : B.Small monomial ∨
    ∀ᶠ y in 𝓝 B.b, ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in B.free ×ˢ 𝓝 y, r ≤ |monomial q|

variable {B} {F : B.Scalar}

/-- Shrink the ordinary neighbourhood once for any single
event on the product filter. -/
theorem ordinary_near {p : B.X × B.Y → Prop} (h : ∀ᶠ q in B.ranges, p q) :
    ∀ᶠ y in 𝓝 B.b, ∀ᶠ q in B.free ×ˢ 𝓝 y, p q := by
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr hV] with y hy
  exact mem_of_superset (prod_mem_prod hU hy) he

theorem Leading.alternative (L : B.Leading F) : B.Small F ∨ B.Away F := by
  have hf := ordinary_near L.factors
  rcases L.order with h | h
  · left
    filter_upwards [h,hf,L.limit] with y hy hf hl
    have ht := (hy.mul hl).congr' (hf.mono fun _ h => h.symm)
    simpa only [zero_mul] using ht
  right
  have he : ∃ᶠ y in 𝓝 B.b, L.coeff y ≠ 0 := not_eventually.mp L.nonzero
  refine (he.and_eventually (h.and (hf.and L.limit))).mono ?_
  rintro y ⟨hy,⟨r,hr,hm⟩,hf,hl⟩
  have hc := abs_pos.mpr hy
  refine ⟨r * (|L.coeff y| / 2),mul_pos hr (half_pos hc),?_⟩
  filter_upwards [hm,hf,hl.abs.eventually (eventually_ge_nhds (half_lt_self hc))] with q hm he hc'
  rw [he,abs_mul]
  exact mul_le_mul hm hc' (half_pos hc).le (abs_nonneg _)

/-- Pointwise convergence with the free inputs held at the hits.
This is weaker than the joint convergence defining Small. -/
def VanishesAtTargets (B : Box) (F : B.Scalar) : Prop :=
  ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 0)

theorem Small.targets (h : B.Small F) : B.VanishesAtTargets F :=
  h.mono fun _ hy => hy.comp (B.hx.prodMk tendsto_const_nhds)

theorem VanishesAtTargets.not_away (h : B.VanishesAtTargets F) : ¬ B.Away F := by
  intro ha
  obtain ⟨y,⟨c,hc,he⟩,hy⟩ := (ha.and_eventually h).exists
  have hv := (B.hx.prodMk tendsto_const_nhds).eventually he
  have hn := ge_of_tendsto hy.abs hv
  rw [abs_zero] at hn
  exact hc.not_ge hn

/-- This permits the formally zero alternative as a separate
estimate on ordinary boxes. -/
def Resolved (B : Box) (F : B.Scalar) : Prop := B.Small F ∨ Nonempty (B.Leading F)

theorem Resolved.alternative (h : B.Resolved F) : B.Small F ∨ B.Away F := by
  rcases h with h | ⟨⟨L⟩⟩
  · exact Or.inl h
  exact L.alternative

theorem Resolved.small (h : B.Resolved F) (ht : B.VanishesAtTargets F) : B.Small F :=
  h.alternative.resolve_right ht.not_away

end Hilbert16.Elimination.Box
