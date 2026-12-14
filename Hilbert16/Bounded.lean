module

public import Hilbert16.AnalyticZeros
public import Hilbert16.Compactify

@[expose] public section

/-!
# Compact effective arguments (§3.7)

The ambient variables of the polynomial expression may be unbounded.
Only the evaluation arguments must stay in a compact set of joint
analyticity. This is the base case before adjoining structural
logarithms and exponentials.
-/

open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {E Z A B P X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable {h : E → Z} {π : A →L[ℝ] E} {f : A → B} {K : Set E}

theorem JetPoly.finite_isolated_zeros (hf : JetPoly h π f) (hK : IsCompact K)
    (hh : AnalyticOnNhd ℝ h K) : (π ⁻¹' K ∩ isolatedZeros f).Finite := by
  obtain ⟨k,g,hg,he⟩ := Compactify.homogenize hf hh
  have ht : (Compactify.box A K ∩ isolatedZeros (fun u => (Compactify.graph π u, g u))).Finite :=
    finiteNear_compact (Compactify.compact_box hK) fun u hu =>
      analytic_finiteNear ((Compactify.analytic_graph π u).prod (hg u hu))
  refine (ht.image Compactify.decode).subset ?_
  rintro z ⟨hz,hi⟩
  exact ⟨Compactify.lift π z, ⟨Compactify.lift_mem hz, Compactify.lift_isolated he hi⟩,
    Compactify.decode_lift _ _⟩

/-- Convergence of effective arguments is sufficient even if the full
sequence of zeros has no convergent subsequence. -/
theorem JetPoly.finite_of_convergent (hf : JetPoly h π f) (z : ℕ → A)
    (hz : ∀ n, z n ∈ isolatedZeros f) {x : E} (hx : Tendsto (π ∘ z) atTop (𝓝 x))
    (hh : AnalyticAt ℝ h x) : (range z).Finite := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh.eventually_analyticAt
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx (Metric.closedBall_mem_nhds _ hr))
  have hp := hf.finite_isolated_zeros (isCompact_closedBall x r) (fun _ hy => hb hy)
  refine (((finite_Iio N).image z).union hp).subset ?_
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact Or.inl ⟨n,hn,rfl⟩
  · exact Or.inr ⟨hN n hn, hz n⟩

/-- The compact restriction is only on effective arguments of original
*solutions*. Every derived solution projects to such a solution. -/
theorem Datum.Presentation.HF_of_compact {D : Datum P X Y} {p : P × X →L[ℝ] E} {U : Set E}
    (r : D.Presentation h p U) (hK : IsCompact K) (hh : AnalyticOnNhd ℝ h K)
    (hm : MapsTo p D.solutions K) : D.HF := by
  intro M N T _ _ _ _ _ _ _ _ _ G hd
  obtain ⟨u,_,hs,hp⟩ := r.derived hd
  obtain ⟨a,ha,he⟩ := hp.clear
  exact (ha.finite_isolated_zeros hK hh).subset fun z hz => ⟨hm (hs hz.1), (he ▸ hz).2⟩

end Hilbert16
