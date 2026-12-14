module

public import Hilbert16.Insertion.ClearedMap
public import Hilbert16.Insertion.ClearedRebuild
public import Hilbert16.Insertion.Radius

@[expose] public section

/-! For a fixed finite re-expansion the reciprocal on the active
chart belongs to the signed algebra. Its input can be an arbitrary
bounded leaf, regular after monomial division on the reference. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} (T : K.Differential) (W : K.WidthRules)
  {α : Type} {M : System α} {B : Box} {G : StateGraph M B} (hg : K.good G)
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) (hf : K.Signed G.chart F)
  {d : B.Scalar} (hd : K.Leaf G.chart d)
  {E : Chart} {p : E.box.X × E.box.Y → B.X × B.Y} (L : E.Radius)
  (ht : Tendsto (p ∘ E.box.slice) E.box.slices B.ranges)
  {N : ℝ} (hw : ∀ᶠ z in E.box.slices, |Insertion.pivot C (p (E.box.slice z))| ≤ N * L.domain.r z)
  {a : Exponent (M.n+1)} (ha : 0 ≤ a) (hu : JointFactor E (G.W.monomial a ∘ p))
  {c : ℝ} (hc : c ≠ 0) (hv : Tendsto (G.W.normalize a d ∘ freeze C ∘ p ∘ E.box.slice) E.box.slices (𝓝 c))
include T W hg hf hd ht hw ha hu hc hv

theorem rebuilt_divisor {r : ℝ} (hr : 0 < r) {q n : ℕ} (hn : q+2 < n)
    (hh : ∀ᶠ i in atTop, r * L.floor.r i^q ≤ |G.W.monomial a (p (E.box.atHit i))|)
    (hs : K.Signed E (Insertion.rebuild C d n ∘ p)) :
    Divisor E L.floor (Insertion.rebuild C d n ∘ p) := by
  have hh' : ∀ᶠ z in E.box.slices, 1 * L.domain.r z^(q+1) ≤ G.W.monomial a (p (E.box.slice z)) := by
    filter_upwards [L.power hu.monomial hr hh] with z hz
    simpa only [comp_apply,one_mul,abs_of_pos (G.W.pos _ _)] using hz
  have hp := (Leaf.pivot C hf).core T W
  have ht' := rebuild_normalize C (W.tame G hg) hp (hd.core T W) ha L.domain ht hw hn one_pos hh' hv
  have he : Divisor E L.floor (G.W.monomial a ∘ p) := ⟨hu,⟨q,r,hr,hh⟩,Eventually.of_forall fun _ => (G.W.pos _ _).ne'⟩
  exact Divisor.of_ratio hs he ⟨c,hc,ht'⟩

theorem rebuilt_quotient {b : B.Scalar} (hb : K.Leaf G.chart b) {r : ℝ} (hr : 0 < r) {q n : ℕ} (hn : q+2 < n)
    (hh : ∀ᶠ i in atTop, r * L.floor.r i^q ≤ |G.W.monomial a (p (E.box.atHit i))|)
    (pull : ∀ {f}, K.Signed G.chart f → K.Signed E (f ∘ p)) :
    K.Signed E ((Insertion.rebuild C b n / Insertion.rebuild C d n) ∘ p) := by
  have hu' := pull (Differential.rebuild C hf T hb.signed n)
  have hd' := pull (Differential.rebuild C hf T hd.signed n)
  have h := rebuilt_divisor T W hg C hf hd L ht hw ha hu hc hv hr hn hh hd'
  have hi := T.inverse hd' h.monomial
  rw [div_eq_mul_inv]
  exact hu'.from_mem ((K.algebra E).mul_mem hu'.mem hi.mem)

end Hilbert16.Insertion.GraphRules
