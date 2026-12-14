module

public import Hilbert16.Flags.CoverRing
public import Hilbert16.Flags.Freezing.Change
public import Hilbert16.Flags.CoverFaithful

@[expose] public section

/-! A transfer profile with frozen jet estimates and independent displacements on
every enlargement of its ordered scales, with the same limiting
ordinary germ. The embedding preserves order and dependent logarithmic relations. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q}
  {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}

lemma TraceValue.change (h : L.TraceValue bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.TraceValue bh y F g := by
  obtain ⟨D,hD,hf,hg⟩ := h
  exact ⟨D,hD.change he,hf.filter_mono (interiorFilter_change he),hg⟩

lemma Displaced.change (h : L.Displaced bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.Displaced bh y F g :=
  TraceValue.change h ((continuous_fst.tendsto (y,(0:Point n Y))).eventually he)

def UniformAction (L : Layout f l n) (y : Y) (F : Point n Y → ℂ) (g : Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : Frame β} {q : ℕ} {H : Layout a m q}
    (R : L.RateMap H) (_ : R.Faithful) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [ProperSpace X] {c : Fin (q+1) → X → ℂ} {x : X},
      (∀ i,H.dep i → AnalyticAt ℂ (c i) x) →
      H.JetDisplaced (liftBG c Y) (x,y) (F ∘ R.project Prod.snd) (g ∘ Prod.snd)

variable [IsScalarTower ℝ ℂ Y]

theorem Model.uniformAction {J : Set Y} (P : L.Model bg J) (hj : J ∈ 𝓝 y) :
    L.UniformAction y P.value P.base := by
  classical
  intro β m _ a q H R _ X _ _ _ _ _ c x hc
  let d := fun i => if H.dep i then c i else 0
  have hd (i) : AnalyticAt ℂ (d i) x := by
    unfold d
    split
    · exact hc _ ‹_›
    exact analyticAt_const
  let K := {u : X × Y | u.2 ∈ J ∧ ∀ i, AnalyticAt ℂ (d i) u.1}
  have hK : K ∈ 𝓝 (x,y) := ((continuous_snd.tendsto (x,y)).eventually hj).and
    ((continuous_fst.tendsto (x,y)).eventually (eventually_all.mpr fun i => (hd i).eventually_analyticAt))
  let Q := P.embed R (K := K) (bh := liftBG d Y) (p := Prod.snd)
    (fun _ _ => analyticAt_snd) (fun _ h => h.1) (fun i _ h => (h.2 i).comp analyticAt_fst)
  have hu := Q.jetDisplaced hK
  have he : Q.value = P.value ∘ R.project Prod.snd := P.embed_value R _ _ _
  rw [he] at hu
  exact hu.change (.of_forall fun u i hi => by simp [liftBG,d,hi])

variable [ProperSpace Y] (h : L.UniformAction y F g)
include h

theorem UniformAction.jetMapped [m.NeBot] (R : L.RateMap H) (hR : R.Faithful) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [ProperSpace X]
    {c : Fin (q+1) → X → ℂ} {x : X} (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {p : X → Y} (hp : AnalyticAt ℂ p x) (he : p x = y) :
    H.JetDisplaced c x (F ∘ R.project p) (g ∘ p) := by
  have ha : AnalyticAt ℂ (fun u => (u,p u)) x := analyticAt_id.prod hp
  have hb : (x,p x) = (x,y) := congrArg (x,·) he
  exact (h R hR hc).rebase ha ha hb hb

lemma UniformAction.jetDisplaced [l.NeBot] (hc : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.JetDisplaced bg y F g :=
  h.jetMapped ⟨id,strictMono_id,fun _ ht => ht⟩ RateMap.Faithful.refl hc analyticAt_id rfl

theorem UniformAction.mapped [m.NeBot] (R : L.RateMap H) (hR : R.Faithful) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [ProperSpace X]
    {c : Fin (q+1) → X → ℂ} {x : X} (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {p : X → Y} (hp : AnalyticAt ℂ p x) (he : p x = y) :
    H.Displaced c x (F ∘ R.project p) (g ∘ p) := (h.jetMapped R hR hc hp he).displaced

lemma UniformAction.displaced [l.NeBot] (hc : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.Displaced bg y F g :=
  h.mapped ⟨id,strictMono_id,fun _ ht => ht⟩ RateMap.Faithful.refl hc analyticAt_id rfl

theorem UniformAction.line (v : Point n Y) :
    L.UniformAction y (fun w => lineDeriv ℂ F w v) (fun u => lineDeriv ℂ g u v.2) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  let d : Point q (X × Y) := (v.1 ∘ Function.invFun R.index,0,v.2)
  have he (w : Point q (X × Y)) (t : ℂ) :
      R.project Prod.snd (w+t • d) = R.project Prod.snd w + t • v := by
    refine Prod.ext (funext fun j => ?_) rfl
    change w.1 (R.index j) + t * v.1 (Function.invFun R.index (R.index j)) = _
    rw [Function.leftInverse_invFun R.inc.injective j]
    rfl
  have ht := (h R hR hc).line d
  refine JetTrace.congr ht (.of_forall ?_) .rfl
  intro w
  apply congrArg (fun k : ℂ → ℂ => deriv k 0)
  exact funext fun t => congrArg F (he (shiftPoint w) t)

end Hilbert16.Flags.Layout
