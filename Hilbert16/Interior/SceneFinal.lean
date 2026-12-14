module

public import Hilbert16.Interior.SceneReweight
public import Hilbert16.Interior.SceneRationalSlope

@[expose] public section

/-!
# Exhaustion of the annular cases and the finite tested subdivision

Keep the original pole separation while subtracting a rational
limiting slope. A second dominant pair then has limiting slope
zero even if simultaneous preparation changes the base clock.
All comparable bins resolve with positive annular order.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {d : ℕ} {U : Generic (RegularField d)} (W : Monomial U RegularField.V)

theorem Monomial.slow {f : Reading d} (ht : Tendsto f U.tested (𝓝 0))
    (he : ∀ᶠ x in U.tested, speed W.A.state.log x (x.1.V x.2) = f x*speed W.A.clock.log x (x.1.V x.2)) :
    covered U := by
  obtain ⟨B⟩ := W.label
  let A := Label.sheet B
  rcases A.or_rational with h|⟨_,q,hq,h⟩
  · exact h
  let S := Scale.tilt B.clock B.nearer 0
  obtain ⟨l,hl⟩ := S.ratio_limit
  have hn : ∀ᶠ x in U.tested, f x*S.ratio (project x) = A.ratio x := by
    filter_upwards [A.motion,he,A.frame.vertical,B.clock.log_deriv,W.A.clock.log_deriv,
      U.from_base.eventually B.clock.valid,U.from_base.eventually W.A.clock.valid]
      with x hm he hv hd hu hi hj
    let v := x.1.V x.2
    change speed W.A.state.log x v = A.ratio x*speed B.clock.log x v at hm
    rw [he,hu.2,hd.2] at hm
    change f x*(B.clock.offset (project x)/W.A.clock.offset (project x)) = _
    unfold v at hm
    field_simp at hm ⊢
    exact hm
  have hr := (ht.mono_left U.tested_le).mul (show Tendsto (S.ratio ∘ project) U.filter (𝓝 l) from hl)
  rw [zero_mul] at hr
  have hz := tendsto_nhds_unique (h.mono_left U.tested_le) (hr.congr' (hn.filter_mono U.tested_le))
  exact (hq (by exact_mod_cast hz)).elim

theorem Monomial.separated_cover (hs : W.A.separated) : covered U := by
  obtain ⟨B⟩ := W.label
  let A := Label.sheet B
  rcases A.or_rational with h|⟨_,q,_,ht⟩
  · exact h
  let S := Scale.tilt B.clock B.nearer q
  let H := W.A.bin S
  have hh := W.A.bin_true S W.motion
  rcases H.classify_fixed hh (W.A.bin_separated S hs) with h|⟨i,k,hi,hk⟩
  · exact h.covered
  let N : Monomial U RegularField.V := ⟨_,H,hh,i,k,hi,hk⟩
  have he := ht.sub_const (q:ℝ)
  rw [sub_self] at he
  refine N.slow he ?_
  filter_upwards [W.A.bin_speed S,A.motion] with x hx hm
  let v := x.1.V x.2
  change speed (W.A.bin S).state.log x v = (A.ratio x-(q:ℝ))*speed B.clock.log x v
  rw [hx,sub_mul]
  exact congrArg (fun a => a-(q:ℝ)*speed B.clock.log x v) hm

theorem complete (U : Generic (RegularField d)) : covered U := by
  obtain ⟨A,h,hs⟩ := separated_seed U
  rcases A.classify_fixed h hs with hh|⟨i,k,hi,hk⟩
  · exact hh.covered
  exact Monomial.separated_cover ⟨d,A,h,i,k,hi,hk⟩ hs

end Hilbert16.Interior.Scene

namespace Hilbert16.Interior

theorem finite_partition (d : ℕ) : ∃ P : FiniteSpace, Nonempty (Partition d P.X) :=
  Scene.partition_of_local Scene.complete

theorem finite_atlas (d : ℕ) : ∃ P : FiniteSpace, ∃ k : ℕ, Nonempty (Atlas d P.X (Fin k)) := by
  obtain ⟨P,⟨A⟩⟩ := finite_partition d
  exact ⟨P,A.count,⟨A.atlas⟩⟩

end Hilbert16.Interior

