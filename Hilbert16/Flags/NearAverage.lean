module

public import Hilbert16.Flags.ActiveAverage

@[expose] public section

/-! Integrating finite transitions on both narrow collars and
the moving sides. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i : Fin (n+1)} {S : Set X} {Q : Filter (β × ℂ)}

lemma wide_narrow (S : Set X) {k : ℕ} {P : (β × X) × ℂ → Prop}
    (hh : ∀ᶠ x in (T.wide S).narrow i k, P x) : ∀ᶠ x in T.narrow i k, ∀ t ∈ S, P (pack x t) := by
  change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
  filter_upwards [hh] with ε hε
  exact (T.every_wide S (O := T.collar i ε)).mp hε

structure AtJoin (i : Fin (n+1)) (Q : Filter (β × ℂ)) : Prop where
  upper : ∀ δ ∈ Ioc (0:ℝ) 1, Q ≤ T.points 0 (T.active i δ)
  lower : ∀ δ ∈ Ioc (0:ℝ) 1, Q ≤ T.points 0 (T.active (prev i) δ)

lemma narrow_join [m.NeBot] (i) : T.AtJoin i (T.narrow i 0) :=
  ⟨fun _ hd _ h => (T.collar_active i 0 hd).mono (fun _ he => he h),fun _ hd => T.narrow_child i 0 hd⟩

lemma flank_atJoin [m.NeBot] (i k) : T.AtJoin i (T.flank i k) :=
  ⟨fun _ hd => (T.flank_active i k hd).trans (T.later (Nat.zero_le k)),
    fun _ hd => (T.flank_child_active i k hd).trans (T.later (Nat.zero_le k))⟩

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Tree n (Y × X) q} {h : q ≤ n+1} {hq : q+1 ≤ n+1}

lemma active_joint_average [CompactSpace S] (M : C(S,ℂ) →L[ℂ] ℂ)
    (hj : (T.wide S).ActiveJointRows (pairOrd ord) D h) : T.ActiveJointRows ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    exact ⟨hj.1.mono (fun _ hh => T.active_joint_mean M hh),fun t => ih t (hj.2 t)⟩

variable [NormedSpace ℂ Y] [NormedSpace ℂ X] {K : Set Y}

lemma packaged_child_join (hQ : T.AtJoin (top hq) Q) (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).ActiveJointRows (pairOrd ord) D ((Nat.le_succ _).trans hq)) :
    ∀ᶠ x in Q, ∀ t : S, T.packaged S ord D.root x t = (T.wide S).eval (pairOrd ord) D.root (pack x t.val) := by
  cases D with
  | pair f =>
    have hu := (hQ.upper 1 ⟨one_pos,le_rfl⟩).trans (T.active_zone _ _ _)
    filter_upwards [ho.mem.filter_mono hu] with x hx t
    exact CompactJet.apply S (fun u hu => (hl (Tree.sign (T.point ord x)) (ord x,u) ⟨hx,hu⟩).continuousAt) t
  | step V I H =>
    obtain ⟨δ,hd,hj⟩ := (tiny.and hv.1).exists
    exact (T.active_packaged_joint hj).filter_mono (hQ.lower _ hd)

variable [CompactSpace S] (M : C(S,ℂ) →L[ℂ] ℂ)

lemma average_tail_join {D : Tree n (Y × X) (q+1)} {d C : ℝ} (hQ : T.AtJoin (top hq) Q)
    (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0) (hj : (T.wide S).ActiveJointRows (pairOrd ord) D hq)
    (he : ∀ᶠ x in Q, ∀ t ∈ S, ‖(T.wide S).sideError (pairOrd ord) D hq d (pack x t)‖ ≤ Real.exp (C-d*T.re (top hq) x)) :
    ∀ᶠ x in Q, ‖T.sideError ord (D.average M) hq d x‖ ≤ Real.exp (‖M‖+C-d*T.re (top hq) x) := by
  cases D with
  | step V I H =>
    obtain ⟨δ,hd,hu⟩ := (tiny.and hj.1).exists
    have hr := (T.active_packaged_joint hu).filter_mono (hQ.upper _ hd)
    have ht := (eventually_all_finset (I.cut d)).mpr fun t _ =>
      T.packaged_child_join hQ (hl.2 t) ho (hj.2 t)
    filter_upwards [hr,ht,he] with x hr ht he
    obtain ⟨v,hv,ht⟩ := T.averaged_cutoff M (i := top hq) (V := V) hr ht
    change ‖T.eval ord (Tree.meanRow M V) x-T.partialSum ord (top hq) (I.cut d) (fun j => Tree.average M (H j)) x‖ ≤ _
    rw [hv,add_sub_assoc,Real.exp_add]
    exact mean_norm M (Real.exp_pos _).le fun t => by rw [ht]; exact he _ t.property

variable [m.NeBot] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [Nonempty S]
theorem near_average (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).ActiveJointRows (pairOrd ord) D h) (hg : (T.wide S).NearFits (pairOrd ord) D h) :
    T.NearFits ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (hl.2 t) (hv.2 t) (hg.2.1 t),fun d => ?_⟩
    · filter_upwards [hv.1,hg.1] with δ hv hg
      exact T.active_mean_regular M ho hv hg
    obtain ⟨C,hC⟩ := hg.2.2 d
    exact ⟨‖M‖+C,T.average_tail_join M (T.narrow_join _) hl ho hv (T.wide_narrow S hC)⟩

end Hilbert16.Flags.Layout.Moving
