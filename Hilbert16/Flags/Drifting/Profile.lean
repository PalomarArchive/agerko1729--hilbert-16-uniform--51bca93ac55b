module

public import Hilbert16.Flags.Drifting.PathCap
public import Hilbert16.Flags.Domain

@[expose] public section

/-! Common exponents can be chosen before the anchor, the
background and the point in the angular strip are fixed. -/

noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags
open CauchyGreen

theorem JetCover.Has.common {β ι : Type*} [Finite ι] {m : Filter β} {C : JetCover m}
    {F : ι → β → ℂ → ℂ} (h : ∀ i,C.Has (F i)) :
    ∃ k,∀ᶠ x in m,∀ i,JetCap (C.T x) (C.δ x) (C.point x) k (F i x) := by
  choose n hn using h
  obtain ⟨k,hk⟩ := (finite_range n).bddAbove
  refine ⟨k,?_⟩
  filter_upwards [eventually_all.mpr hn,C.grows.eventually_ge_atTop 2] with x hx ht i
  exact (hx i).mono ht (C.nonneg _) (hk (mem_range_self i))

namespace Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (A p q : ℝ)

def objectAt (o : {j // j ≤ i} ⊕ Option Bool) : ℂ → ℂ :=
  match o with
  | .inl j => L.path a b j
  | .inr none => Complex.exp ∘ L.path a b i
  | .inr (some true) => L.sideFn a b i A p
  | .inr (some false) => L.sideFn a b i A q

def JetProfile (k : ℕ) (z : ℂ) : Prop :=
  ∀ o,JetCap (Real.exp (L.realPath a b i z.re)) (L.baseJet b i z) z k (L.objectAt a b i A p q o)

variable {A p q} (B W Y : ℝ)
theorem drift_profile [l.NeBot] (hW : 2 ≤ W) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ k, ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ z ∈ L.angularStrip a b i B 2,
      L.JetProfile a b i A p q k z := by
  let R := L.driftRay B W Y
  let w := R.strip i 2
  have hc : L.DriftCover w := L.drift_cover hW i
  have h : R.SmoothSlab w i := L.driftSmoothSlab hW i
  let C := R.jetCover w i
  have hb (k) (hk : k ≤ i) (hd : L.dep k) : C.Has (fun p => R.test p.1 k) := by
    refine ⟨1,?_⟩
    filter_upwards [hc,C.grows.eventually_ge_atTop (max 1 (2*Y))] with x hx ht
    obtain ⟨ht,hy⟩ := max_le_iff.mp ht
    let b := R.test x.1
    let z := R.site x
    have hv : ‖b k z‖ ≤ Y := x.1.2.1.2.bounded _ hx k hd
    have hu : ‖fderiv ℝ (b k) z‖ ≤ Y := by
      rw [← norm_iteratedFDeriv_one]
      exact x.1.2.1.2.size _ hx k hd 1 (by norm_num)
    refine ⟨x.1.2.1.2.smooth _ hx k hd,?_,?_⟩
    · change ‖b k z‖ + ‖fderiv ℝ (b k) z‖ ≤ C.T x ^ 1
      rw [pow_one]; linarith
    rw [pow_one]
    exact (L.le_biggest (fun j => jetNorm (dbar (b j)) z) hk hd).trans
      (le_mul_of_one_le_left (C.nonneg x) ht)
  have he (o) : C.Has (fun x => L.objectAt (R.anchor x.1) (R.test x.1) i A p q o) := by
    rcases o with j|(_|t)
    · exact h.path_cap hb j.2
    · exact (h.path_cap hb le_rfl).exp (h.exp_cap le_rfl)
    cases t
    · exact h.side_cap hb A hq
    · exact h.side_cap hb A hp
  obtain ⟨k,hh⟩ := JetCover.Has.common he
  refine ⟨k,?_⟩
  filter_upwards [L.driftPackets_iff.mp (slab_iff.mp hh)] with a hh b hb z hz o
  have hm := hh b hb _ hz.1 _ hz.2 o
  change JetCap (Real.exp (L.realPath a b i z.re)) (L.baseJet b i (point z.re z.im)) (point z.re z.im) k _ at hm
  rwa [point_re_im] at hm
end Layout
end Hilbert16.Flags
