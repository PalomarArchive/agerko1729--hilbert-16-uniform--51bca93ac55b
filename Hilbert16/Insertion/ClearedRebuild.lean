module

public import Hilbert16.Insertion.ClearedStart

@[expose] public section

/-! Re-expansion of a denominator regular only after restriction.
The approximant is divided by the *active* monomial. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {ι : Type*} {l : Filter ι} {α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
  (hg : G.Tame) (hp : Core B.ranges (pivot C)) {d : B.Scalar} (hd : Core B.ranges d)
  {a : Exponent (M.n+1)} (ha : 0 ≤ a) (L : Floor l)
  {x : ι → B.X × B.Y} (hx : Tendsto x l B.ranges)
  {N : ℝ} (hw : ∀ᶠ i in l, |pivot C (x i)| ≤ N * L.r i)
include hg hp hd ha hx hw

theorem rebuild_normalize {n q : ℕ} (hn : q+1 < n) {r : ℝ} (hr : 0 < r)
    (hv : ∀ᶠ i in l, r * L.r i ^ q ≤ G.W.monomial a (x i))
    {c : ℝ} (hc : Tendsto (G.W.normalize a d ∘ freeze C ∘ x) l (𝓝 c)) :
    Tendsto (G.W.normalize a (rebuild C d n) ∘ x) l (𝓝 c) := by
  let u := G.W.monomial a
  have hv' : ∀ᶠ i in l, r * L.r i^q ≤ |u (x i)| := hv.mono fun _ h => h.trans (le_abs_self _)
  have ht : Tendsto (fun i => u (freeze C (x i)) / u (x i)) l (𝓝 1) := by
    rcases ha.eq_or_lt with h | h
    · simp only [u,← h,Scales.one,Pi.one_apply,div_one]; exact tendsto_const_nhds
    exact active_divisor C L hp hg h hx hw (Or.inr ⟨q,r,hr,hv'⟩)
  have he := (hc.mul ht).sub (rebuild_relative C L hx hw hp hd hn hr hv')
  rw [mul_one,sub_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  change d (freeze C (x i)) / u (freeze C (x i)) * (u (freeze C (x i)) / u (x i)) -
    (d (freeze C (x i)) - rebuild C d n (x i)) / u (x i) = rebuild C d n (x i) / u (x i)
  rw [← mul_div_assoc,div_mul_cancel₀ _ (G.W.pos _ _).ne',sub_div,sub_sub_cancel]

omit hg hp hd ha hx hw

theorem Divisor.of_ratio {D : Chart} {f g : D.Scalar} {K : GraphRules} (hf : K.Signed D f)
    {U : HitFloor} (h : Divisor D U g) (hu : D.box.Stable (f/g)) : Divisor D U f := by
  have hm : D.Monomial ((f/g)*g) := (Chart.monomial_of_stable (B := D) hu).mul h.monomial
  have he : (f/g)*g =ᶠ[D.box.nearby] f := h.nonzero.mono fun _ hz => div_mul_cancel₀ _ hz
  have ht := he.filter_mono D.box.ranges_le_nearby
  exact of_signed hf (hm.congr ((D.box.slice_limit _).eventually ht))
    (((hu.visible U).mul h.visible).congr (D.box.hits.eventually ht))

end Hilbert16.Insertion
