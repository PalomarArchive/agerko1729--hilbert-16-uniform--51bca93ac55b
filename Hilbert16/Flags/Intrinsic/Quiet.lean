module

public import Hilbert16.Flags.Intrinsic.ImplicitLimit
public import Hilbert16.Flags.IntermediateTrace

@[expose] public section

/-! Taylor estimates with a frozen trial parameter imply
the mixed derivative estimates on the moving root. -/

noncomputable section
open Function Topology Filter Set
namespace Hilbert16.Flags.ImplicitJet
open DiscEstimate
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (c : ℂ)

structure Quiet : Prop where
  hol : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x)
  limit : Tendsto (fun x => u x (z x)) l (𝓝 c)
  positive : ∀ k,0 < k → Tendsto (speed z u k) l (𝓝 0)

variable {l z u c}
lemma Quiet.congr {v : α → ℂ → ℂ} (h : Quiet l z u c) (he : ∀ᶠ x in l,u x =ᶠ[𝓝 (z x)] v x) :
    Quiet l z v c :=
  ⟨(h.hol.and he).mono (fun _ h => h.1.congr h.2),h.limit.congr' (he.mono fun _ e => e.eq_of_nhds),
    fun k hk => (h.positive k hk).congr' (he.mono fun _ e => e.iteratedDeriv_eq k)⟩

theorem Quiet.of_tiny {w : α → ℂ}
    (h : ∀ (n : ℕ) (ε : ℝ),0 < ε → ∀ᶠ x in l,∃ a,TinySpan (u x - fun _ => c) a n ε (w x)) :
    Quiet l (fun x => (w x).re) u c := by
  let z : α → ℂ := fun x => (w x).re
  have hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x) := by
    filter_upwards [h 0 1 one_pos] with x hx
    have hh := hx.choose_spec.analytic.add (analyticAt_const (v:=c))
    exact hh.congr (.of_forall fun _ => sub_add_cancel _ _)
  have ht (k : ℕ) : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)) l (𝓝 0) := by
    have ha : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)/(k.factorial:ℂ)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [h k (ε/2) (half_pos hε)] with x hx
      rw [dist_zero_right]
      exact (hx.choose_spec.coeff _ le_rfl).trans_lt (half_lt_self hε)
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simpa only [div_mul_cancel₀ _ hn,zero_mul] using ha.mul_const (k.factorial:ℂ)
  refine ⟨hu,?_,fun k hk => (ht k).congr' ?_⟩
  · simpa only [iteratedDeriv_zero,Pi.sub_apply,sub_add_cancel,zero_add] using (ht 0).add_const c
  filter_upwards [hu] with x hx
  rw [iteratedDeriv_sub hx.contDiffAt contDiffAt_const]
  simp [speed,iteratedDeriv_const,hk.ne',z]

variable (z u) (f : α → V → ℂ)

def slice (j : ℕ) (x : α) (w : ℂ) := mix (f x) 0 j (w,u x (z x))

variable {z u f}
theorem Slow.of_slices (h : ∀ᶠ x in l, AnalyticAt ℂ (f x) (z x,u x (z x)))
    (hq : ∀ j,∃ c,Quiet l z (slice z u f j) c) : Slow l z u f := by
  refine ⟨h,fun j => ?_,fun k j hk => ?_⟩
  · obtain ⟨c,hc⟩ := hq j
    exact ⟨‖c‖+1,hc.limit.norm.eventually_le_const (lt_add_one _)⟩
  obtain ⟨c,hc⟩ := hq j
  exact (hc.positive k hk).congr' (h.mono fun _ h => frozen h k j)

theorem Quiet.solve (h : Slow l z u f) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
    {a : ℂ} (ha : a ≠ 0) (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 a))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) (hl : Tendsto (fun x => u x (z x)) l (𝓝 c)) :
    Quiet l z u c :=
  ⟨hu,hl,fun k hk => h.implicit hu ha hd he k k hk le_rfl⟩

theorem Quiet.apply {b : ℂ} (hu : Quiet l z u b) (h : Slow l z u f)
    (hl : Tendsto (fun x => f x (z x,u x (z x))) l (𝓝 c)) :
    Quiet l z (fun x => read (f x) (u x)) c :=
  ⟨(h.analytic.and hu.hol).mono (fun _ h => read_analytic h.1 h.2),hl,
    fun k hk => h.transport hu.hol (fun a ha _ => hu.positive a ha) k le_rfl 0 0 hk⟩

end Hilbert16.Flags.ImplicitJet
