module

public import Hilbert16.Flags.Intrinsic.Quiet
public import Hilbert16.Flags.FiniteSlow

@[expose] public section

/-! Frozen slices through a finite derivative order suffice
for the same order of differentiability of the branch. -/

noncomputable section
open Function Topology Filter Set
namespace Hilbert16.Flags.ImplicitJet
open DiscEstimate
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (c : ℂ)

structure QuietThrough (N : ℕ) : Prop where
  hol : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x)
  limit : Tendsto (fun x => u x (z x)) l (𝓝 c)
  positive : Stops l z u N

variable {l z u c} {N : ℕ}
lemma QuietThrough.congr {v : α → ℂ → ℂ} (h : QuietThrough l z u c N) (he : ∀ᶠ x in l,u x =ᶠ[𝓝 (z x)] v x) :
    QuietThrough l z v c N :=
  ⟨(h.hol.and he).mono (fun _ h => h.1.congr h.2),h.limit.congr' (he.mono fun _ e => e.eq_of_nhds),
    fun k hk hN => (h.positive k hk hN).congr' (he.mono fun _ e => e.iteratedDeriv_eq k)⟩

theorem QuietThrough.of_tiny {w : α → ℂ}
    (h : ∀ (ε : ℝ),0 < ε → ∀ᶠ x in l,∃ a,TinySpan (u x - fun _ => c) a N ε (w x)) :
    QuietThrough l (fun x => (w x).re) u c N := by
  let z : α → ℂ := fun x => (w x).re
  have hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x) := by
    filter_upwards [h 1 one_pos] with x hx
    have hh := hx.choose_spec.analytic.add (analyticAt_const (v:=c))
    exact hh.congr (.of_forall fun _ => sub_add_cancel _ _)
  have ht (k : ℕ) (hN : k ≤ N) : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)) l (𝓝 0) := by
    have ha : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)/(k.factorial:ℂ)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [h (ε/2) (half_pos hε)] with x hx
      rw [dist_zero_right]
      exact (hx.choose_spec.coeff _ hN).trans_lt (half_lt_self hε)
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simpa only [div_mul_cancel₀ _ hn,zero_mul] using ha.mul_const (k.factorial:ℂ)
  refine ⟨hu,?_,fun k hk hN => (ht k hN).congr' ?_⟩
  · simpa only [iteratedDeriv_zero,Pi.sub_apply,sub_add_cancel,zero_add] using (ht 0 (by omega)).add_const c
  filter_upwards [hu] with x hx
  rw [iteratedDeriv_sub hx.contDiffAt contDiffAt_const]
  simp [speed,iteratedDeriv_const,hk.ne',z]

variable (z u) (f : α → V → ℂ)


variable {z u f}
theorem SlowThrough.of_slices (h : ∀ᶠ x in l, AnalyticAt ℂ (f x) (z x,u x (z x)))
    (hq : ∀ j ≤ N,∃ c,QuietThrough l z (slice z u f j) c (N-j)) : SlowThrough l z u f N := by
  refine ⟨h,fun j hj => ?_,fun k j hk he => ?_⟩
  · obtain ⟨c,hc⟩ := hq j (by omega)
    exact ⟨‖c‖+1,hc.limit.norm.eventually_le_const (lt_add_one _)⟩
  obtain ⟨c,hc⟩ := hq j (by omega)
  exact (hc.positive k hk (by omega)).congr' (h.mono fun _ h => frozen h k j)

theorem QuietThrough.solve (h : SlowThrough l z u f N) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
    {a : ℂ} (ha : a ≠ 0) (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 a))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) (hl : Tendsto (fun x => u x (z x)) l (𝓝 c)) :
    QuietThrough l z u c N :=
  ⟨hu,hl,h.implicit hu ha hd he N le_rfl⟩

theorem QuietThrough.apply {b : ℂ} (hu : QuietThrough l z u b N) (h : SlowThrough l z u f N)
    (hl : Tendsto (fun x => f x (z x,u x (z x))) l (𝓝 c)) :
    QuietThrough l z (fun x => read (f x) (u x)) c N :=
  ⟨(h.analytic.and hu.hol).mono (fun _ h => read_analytic h.1 h.2),hl,
    fun k hk hN => h.transport hu.hol hu.positive k hN 0 0 hk hN⟩

end Hilbert16.Flags.ImplicitJet

