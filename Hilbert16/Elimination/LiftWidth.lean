module

public import Hilbert16.Elimination.CentreImage

@[expose] public section

/-!
# The bounded lift over a visible centre (§8.89, step 5b)

The lifted ordinary space adds one real coordinate. Its
anchors use the exact width, before any input correction.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D)

def ratio (i : ℕ) := A.w F m (R.σ i) / R.width (D.atHit i)

theorem ratio_bound (ht : Transverse C) : ∃ M : ℝ, ∀ᶠ i in atTop, |R.ratio i| ≤ M := by
  obtain ⟨κ,hκ,h⟩ := ht
  refine ⟨max 1 ((R.limit+1)/κ),?_⟩
  filter_upwards [R.inc.tendsto_atTop.eventually h,D.hits.eventually R.mass,R.hit] with i hl hu he
  have hr := R.width_pos (D.atHit i)
  rw [he] at hu
  have hp : |R.ratio i|^(2*m.factorial) ≤ (R.limit+1)/κ := by
    rw [ratio,abs_div,abs_of_pos hr,div_pow,div_le_div_iff₀ (pow_pos hr _) hκ,mul_comm]
    exact hl.2.trans ((div_le_iff₀ (pow_pos hr _)).mp hu.2)
  rcases le_total |R.ratio i| 1 with hw | hw
  · exact hw.trans (le_max_left _ _)
  exact (le_self_pow₀ hw (by positivity)).trans (hp.trans (le_max_right _ _))

structure BoundedLift where
  φ : ℕ → ℕ
  inc : StrictMono φ
  u : ℝ
  lim : Tendsto (R.ratio ∘ φ) atTop (𝓝 u)

theorem boundedLift (ht : Transverse C) : Nonempty R.BoundedLift := by
  obtain ⟨M,hM⟩ := R.ratio_bound ht
  have hh : ∀ᶠ i in atTop, R.ratio i ∈ Icc (-M) M := hM.mono fun _ hi => abs_le.mp hi
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  exact ⟨⟨φ,hφ,v,hv⟩⟩

namespace BoundedLift
variable {R} (V : R.BoundedLift)

abbrev box : Box where
  X := D.X
  Y := D.Y × ℝ
  free := D.free
  x := D.x ∘ V.φ
  y := fun i => (D.y (V.φ i),R.ratio (V.φ i))
  b := (D.b,V.u)
  hx := D.hx.comp V.inc.tendsto_atTop
  hy := (D.hy.comp V.inc.tendsto_atTop).prodMk_nhds V.lim

abbrev axis : V.box.Axis where
  E := D.Y
  e := ContinuousLinearEquiv.refl ℝ _
  origin := 0

@[simp] theorem coords (y) : V.axis.coords y = y := by
  change y - 0 = y
  exact sub_zero _

theorem dim (h : D.dim ≤ A.rest.dim) : V.box.dim ≤ B.dim := by
  rw [← A.dim,← V.axis.dim]
  exact Nat.add_le_add_right h 1

def ref (q : ℕ × D.Y) := (D.x (V.φ q.1),q.2)

theorem ref_limit : Tendsto V.ref (atTop ×ˢ 𝓝 V.axis.b) D.ranges := by
  simp only [Axis.b,coords]
  exact D.slice_limit _ |>.comp ((V.inc.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)

def reference : SectionWidth C V.axis where
  param := R.forward ∘ V.ref
  width := R.width ∘ V.ref
  lower := R.limit/2
  positive := half_pos R.positive
  upper := R.limit+1
  large := by
    simp only [Axis.b,coords]
    exact R.large.comp ((V.inc.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
  small := R.small.comp V.ref_limit
  mass := V.ref_limit.eventually R.mass

def param (q : V.box.X × V.box.Y) := (q.1,q.2.1)
def width (q : V.box.X × V.box.Y) := R.width (V.param q)
def forward (q : V.box.X × V.box.Y) := (R.forward (V.param q),V.width q * q.2.2)

theorem hits : ∀ᶠ i in atTop,
    V.forward (V.box.atHit i) = (A.rest.atHit (R.σ (V.φ i)),A.w F m (R.σ (V.φ i))) := by
  filter_upwards [V.inc.tendsto_atTop.eventually R.hit] with i hi
  exact Prod.ext hi (mul_div_cancel₀ _ (R.width_pos _).ne')

end BoundedLift
end Hilbert16.Elimination.Box.Axis.CentreImage
