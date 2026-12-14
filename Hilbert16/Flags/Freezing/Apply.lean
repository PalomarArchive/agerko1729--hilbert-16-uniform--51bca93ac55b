module

public import Hilbert16.Flags.Freezing.Since
public import Hilbert16.Flags.Freezing.Operation

@[expose] public section

/-! Moving tests for composition. A compact range suffices for a
local analytic operation. Polynomial growth also allows unbounded ranges. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M : ℝ}

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable {A B U p e : ℝ}

omit [NormedSpace ℝ Y] in
lemma Moving.Inputs.active_balanced [m.NeBot] {T : L.Moving m A B U p}
    {ord : β × ℂ → Y} {V : Set Y} (ho : T.Inputs bg J V ord) (i e) :
    ∀ᶠ x in T.points 0 (T.active i e),L.Balanced bg (T.point ord x) := by
  have he := ho.background.filter_mono ((T.active_zone i e 0).trans (T.zone_le (Fin.zero_le _) 0))
  filter_upwards [he] with x hx
  have ht : T.point ord x = L.jointPoint bg (T.a x.1) (x.2,ord x) :=
    Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hx i).symm) rfl
  rw [ht];exact L.joint_balanced _ _ _

def JetOperator (g : (ι → ℂ) → ℂ) (N : ℕ) (H : ℝ) (a : ι → ℂ) :=
  AnalyticAt ℂ g a ∧ ∀ k ≤ N,‖iteratedFDeriv ℝ k g a‖ ≤ H

variable {k : ℕ}

lemma Moving.freeze_simul_since [m.NeBot] {A B U p e : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {F : ι → Point n Y → ℂ} {S : ι → RowFormula n Y}
    (h : ∀ j,∃ r > 0,∃ C,∀ᶠ x in T.points k (T.active i e),L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)) :
    ∃ r > 0,∃ C ≥ 0,∀ᶠ x in T.points k (T.active i e),∀ j,L.FrozenAt bg i (F j) (S j) N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x) := by
  have he : T.points k (T.active i e) = (T.delay k).points 0 ((T.delay k).active i e) := by
    rw [T.delay_points,add_zero];rfl
  rw [he] at h ⊢
  exact (T.delay k).freeze_simul h

variable {G : ι → Point n Y → ℂ} {g : (ι → ℂ) → ℂ}

def SinceOp (L : Layout f l n) (k : ℕ) (M : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
    (G : ι → Point n Y → ℂ) (g : (ι → ℂ) → ℂ) :=
  ∀ A ≥ M,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {V : Set Y},T.Inputs bg J V ord →
    ∀ᶠ e in 𝓝[>] (0:ℝ),∀ N,∀ C ≥ (0:ℝ),∃ W, ∀ᶠ x in T.points k (T.active i e),
      (∀ j,‖G j (T.point ord x)‖ ≤ Real.exp (C*(1+T.re i x+costHeight i x.2))) →
      JetOperator g N (Real.exp (W*(1+T.re i x+costHeight i x.2))) (fun j => G j (T.point ord x))

theorem FreezingSince.apply (h : ∀ j,L.FreezingSince k M bg J i (G j)) (hg : L.SinceOp k M bg J i G g) :
    L.FreezingSince k M bg J i (fun w => g (fun j => G j w)) := by
  choose S hs ht using h
  refine ⟨_,RowFormula.Stationary.apply hs g,?_⟩
  intro A hA β m _ B U p T ord V ho
  filter_upwards [eventually_all.mpr (fun j => ht j A hA T ho),hg A hA T ho,TestPath.small_parameters one_pos] with e ht hg he N
  obtain ⟨r,hr,C,hc,hx⟩ := T.freeze_simul_since (fun j => ht j N)
  obtain ⟨W,hW⟩ := hg N C hc
  let K := jetSize.opCost N C W
  refine ⟨_,half_pos hr,K,?_⟩
  filter_upwards [hx,hW,(ho.active_balanced i e).filter_mono (T.later (Nat.zero_le k)),
    T.priced (i := i) ord he k (half_pos hr) K] with x hx hW hb hm
  have he (j) := (hx j).reads.self_of_nhds _ hb rfl
  have hv (j) : ‖G j (T.point ord x)‖ ≤ Real.exp (C*(1+T.re i x+costHeight i x.2)) := by
    rw [he]
    have hp := (jetSize.single _ _ (Nat.zero_le N)).trans (hx j).growth
    rw [norm_iteratedFDeriv_zero,jetPrice_mul hm.nonneg] at hp
    exact hp
  have hu := hW hv
  simp only [he] at hu
  exact FrozenAt.priced_op hx hr.le hc hm hu.1 hu.2

abbrev FreezingOp (L : Layout f l n) (M : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
    (G : ι → Point n Y → ℂ) (g : (ι → ℂ) → ℂ) := L.SinceOp 0 M bg J i G g

theorem FreezingOn.apply (h : ∀ j,L.FreezingOn M bg J i (G j)) (hg : L.FreezingOp M bg J i G g) :
    L.FreezingOn M bg J i (fun w => g (fun j => G j w)) :=
  FreezingSince.apply (k := 0) h hg

omit [NormedSpace ℝ Y] in
lemma FreezingOp.since (h : L.FreezingOp M bg J i G g) (k : ℕ) : L.SinceOp k M bg J i G g := by
  intro A hA β m _ B U p T ord V ho
  filter_upwards [h A hA T ho] with e he N C hc
  obtain ⟨W,hW⟩ := he N C hc
  exact ⟨W,hW.filter_mono (T.later (Nat.zero_le k))⟩

lemma JetOperator.compact {V : Set (ι → ℂ)} (hv : IsCompact V) (hg : AnalyticOnNhd ℂ g V) (N) :
    ∃ M,∀ y ∈ V,JetOperator g N M y := by
  have h (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k g) V := fun y hy =>
    ((hg y hy).restrictScalars.contDiffAt (n := k)).continuousAt_iteratedFDeriv le_rfl |>.continuousWithinAt
  choose M hM using fun k => hv.exists_bound_of_continuousOn (h k)
  refine ⟨∑ k ∈ Finset.range (N+1),|M k|,fun y hy => ⟨hg y hy,fun k hk => ?_⟩⟩
  exact ((hM k y hy).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |M j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma JetOperator.enlarge {v : ι → ℂ} (h : JetOperator g N C v) (hk : C ≤ K) : JetOperator g N K v :=
  ⟨h.1,fun k hh => (h.2 k hh).trans hk⟩

end Hilbert16.Flags.Layout
