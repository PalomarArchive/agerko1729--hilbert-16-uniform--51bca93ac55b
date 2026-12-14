module

public import Hilbert16.Flags.ResponseEnds
public import Hilbert16.Flags.Freezing.Price
public import Hilbert16.Flags.Segment.Orders

@[expose] public section

/-! Bounds through a fixed order on the complex trial.
Only the parent may spend an exponential loss. The bound on
the parent need not be uniform in the required order. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Response
open Layout Transfer Implicit
variable {α ι : Type} [Fintype ι] {m : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i j : Fin (n+1)}
  {P : Probe (Point n (ι→ℂ))} {F : Point n (ι→ℂ) → ℂ} {H : RowFormula n (ι→ℂ)}
  {c : P.I → ℂ} {C b : ℝ} {N : ℕ}
local notation "U" => (Complex.re ∘ P.z)

def FreezesAt (L : Layout f m n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (i : Fin (n+1))
    (P : Probe (Point n (ι→ℂ))) (c : P.I → ℂ) (N : ℕ) (F : Point n (ι→ℂ) → ℂ) :=
  ∃ H r C, ∀ᶠ x in P.l,L.FrozenAt bg i F H N r (jetPrice i (P.point x) (c x) C) (P.point x)

lemma Sampling.growing (hs : Sampling L bg j P) (hr : ∀ᶠ x in P.l,∃ r,
    L.FrozenAt bg j F H N r (jetPrice j (P.point x) (c x) C) (P.point x))
    (hc : HeightBound P c) (hh : ∀ᶠ x in P.l,0 ≤ height j (P.point x))
    (hb : Rate P.l U b (fun x => Real.exp (C*(1+height j (P.point x))))) :
    Orders P.l U b N P.anchor (fun x => F ∘ P.sample x) := by
  have hg : Rate P.l U b (fun x => jetSize N H.live (lowerPoint j (P.point x))) := by
    refine hb.mul_slow (price_bound j P hc C) ?_
    filter_upwards [hr,hh] with x ⟨r,hr⟩ hh
    rw [Real.norm_of_nonneg (size_nonneg ..),Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_add,← mul_add]
    have he := hr.growth
    rw [jetPrice_mul hh] at he
    exact he
  have hv : Orders P.l U b N (lowerPoint j ∘ P.point) (fun _ => H.live) :=
    ⟨hr.mono fun _ ⟨_,hx⟩ => hx.smooth,fun k hk =>
      hg.of_le (.of_forall fun _ => (size_le hk ..).trans (le_abs_self _))⟩
  refine ((hv.comp (x:=P.anchor) (f:=cutSample j P) P.large (hs.levels N))).congr ?_
  filter_upwards [hr,hs.hol,hs.balanced] with x ⟨_,hx⟩ hh hb
  filter_upwards [hh.continuousAt.eventually hx.reads,hb] with w hw hb
  exact (hw _ hb rfl).symm

theorem Sampling.parent (hs : Sampling L bg i P) (hz : P.z =ᶠ[P.l] coord i ∘ P.point)
    (hc : HeightBound P c) (hr : FreezesAt L bg i P c N F) :
    ∃ b,Orders P.l U b N P.anchor (fun x => F ∘ P.sample x) := by
  obtain ⟨H,r,C,hC⟩ := hr
  have hh : Tendsto (height i ∘ P.point) P.l atTop := P.large.congr' (hz.fun_comp Complex.re)
  refine ⟨-(2*|C|),hs.growing (hC.mono fun _ hx => ⟨r,hx⟩) hc (hh.eventually_ge_atTop 0) ?_⟩
  intro t ht
  filter_upwards [P.large.eventually_ge_atTop 1,hz] with x hx he
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  change 1 ≤ (P.z x).re at hx
  change C*(1+height i (P.point x)) ≤ -t*(P.z x).re
  have hu : height i (P.point x) = (P.z x).re := congrArg Complex.re he.symm
  rw [hu]
  calc
    _ ≤ |C| *(2*(P.z x).re) := by gcongr <;> first | exact le_abs_self C | linarith
    _ = 2*|C| *(P.z x).re := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem Sampling.child {w : P.I → Point n (ι→ℂ)} (hs : Sampling L bg j P)
    (hw : Overlap L i w P.l) (hj : j < i) (hz : P.z = coord i ∘ w) (he : w =ᶠ[P.l] P.point)
    (hc : HeightBound P c) (hr : FreezesAt L bg j P c N F) :
    Orders P.l U 0 N P.anchor (fun x => F ∘ P.sample x) := by
  obtain ⟨H,r,C,hC⟩ := hr
  have hh := (hw.large j hj.le).congr' (he.fun_comp (height j))
  refine hs.growing (hC.mono fun _ hx => ⟨r,hx⟩) hc (hh.eventually_ge_atTop 0) ?_
  rw [hz]
  exact (hw.growth hj C).congr (he.fun_comp (fun t => Real.exp (C*(1+height j t))))

end Hilbert16.Flags.Response
