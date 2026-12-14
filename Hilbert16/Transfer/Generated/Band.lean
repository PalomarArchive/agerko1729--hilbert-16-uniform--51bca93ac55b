module

public import Hilbert16.Transfer.Generated.Extend
public import Hilbert16.Transfer.Generated.Compact

@[expose] public section

/-! Band estimates for a convergent expression in positive
monomials and arbitrary exponential prefactors. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Generated
variable {q : ℕ} {Y I P' : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [Fintype P'] [Fintype I] {J : Set Y} {ord : β × ℂ → Y}
  {H : P' → Space Y I ℂ → ℂ} (a : Generators (q+1) P' I) (z : q+1 ≤ n+1)

def read {q : ℕ} (h : q ≤ n+1) (a : Generators q P' I)
    (H : P' → Space Y I ℂ → ℂ) (ord : β × ℂ → Y) (x : β × ℂ) :=
  a.read (character (T.stack h)) H (ord x) x

structure OnBand (ord : β × ℂ → Y) (J : Set Y) (i : Fin (n+1)) : Prop where
  compact : IsCompact J
  mem : ∀ᶠ x in T.points 0 (T.zone i), ord x ∈ J
  hol : ∀ᶠ x in T.points 0 (T.zone i), match drift with
    | none => AnalyticAt ℂ (fun w => ord (x.1,w)) x.2
    | some _ => True

variable [m.NeBot]

lemma OnBand.higher {T : L.Moving m A B U p drift} (ho : T.OnBand ord J i) (hi : i ≤ j) :
    T.OnBand ord J j :=
  ⟨ho.compact,ho.mem.filter_mono (T.zone_le hi 0),ho.hol.filter_mono (T.zone_le hi 0)⟩

lemma regular_read (T : L.Moving m A B U p) (hA : 0 < A) (hb : ∀ j, Buffers A (extend z (a.step j)))
    (ho : T.OnBand ord J (top z)) (h : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.Regular (top z) 0 (T.zone (top z)) (T.read z a H ord) := by
  let χ := character (T.stack z)
  let R := a.inputs χ
  let i := top z
  have hr : Tendsto R (T.points 0 (T.zone i)) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => T.character_small z hA (a.pos j) (hb j) 0
  have hl : ∀ᶠ x in T.points 0 (T.zone i), AnalyticAt ℂ (fun w => R (x.1,w)) x.2 := by
    filter_upwards [eventually_all.mpr (fun j => T.character_hol z (a.step j) 0)] with x hx
    exact AnalyticAt.pi hx
  have ht : T.read z a H ord = ∑ u, χ (.ofAdd (a.shift u)) * (fun x => H u (ord x,R x)) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [ht]
  refine Regular.sum ?_ ((T.re_large i 0).eventually_ge_atTop 0)
  intro u _
  obtain ⟨C,hC⟩ := bounded_compact (fun y hy => h y hy u) ho.compact ho.mem hr
  refine (T.character_regular z hA (a.shift u) 0).mul (.of_hol ?_ (.bounded (hC.mono fun _ h => h.1)))
  filter_upwards [hC,ho.hol,hl] with x hC ho hl
  exact hC.2.comp_of_eq (ho.prod hl) rfl

omit [m.NeBot] in
lemma truncate_read (H : P' → Space Y I ℂ → ℂ) (ord : β × ℂ → Y) (d : ℝ) :
    (fun x => a.truncate (character (T.stack z)) H d (ord x) x) =
      ∑ t ∈ a.cut d, Expansion.weight (T.Z (top z)) (-t) *
        T.read ((Nat.le_succ _).trans z) (a.child t) (a.fn H t) ord := by
  funext x
  simp only [Generators.truncate,Generators.term,Finset.sum_apply,Pi.mul_apply,read,
    remaining_character,T.stack_tail,T.first_character]

theorem extraction_read (ho : T.OnBand ord J (top z)) (h : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0))
    (he : ε ∈ Ioc (0:ℝ) 1) (d : ℝ) :
    Expansion.Estimate (T.points 0 (T.collar (top z) ε)) (T.re (top z))
      (T.read z a H ord - ∑ t ∈ a.cut d, Expansion.weight (T.Z (top z)) (-t) *
        T.read ((Nat.le_succ _).trans z) (a.child t) (a.fn H t) ord) d := by
  let i := top z
  have hc := T.collar_core i 0 he
  have hr := T.stack_separated z (show ε/2 ∈ Ioc (0:ℝ) 1 from ⟨half_pos he.1,by linarith [he.2]⟩) 0
  let e := Exponent.cons d (0 : Exponent q)
  have ht := a.transition_compact (character (T.stack z)) (fun u hu => (hr.small _ hu).mono_left hc)
    h ho.compact (ho.mem.filter_mono (T.collar_zone i 0 he)) d e le_rfl
  have hn : -e = Exponent.cons (-d) 0 := by
    apply neg_eq_of_add_eq_zero_left
    simp [e,← Exponent.cons_add]
  rw [hn,T.first_character,neg_neg] at ht
  rw [← T.truncate_read]
  refine ⟨0,?_⟩
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ one_pos)] with x hx
  rw [dist_zero_right,norm_mul,Expansion.norm_weight] at hx
  rw [Real.exp_sub,Real.exp_zero,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hx.le

end Hilbert16.Flags.Layout.Moving
