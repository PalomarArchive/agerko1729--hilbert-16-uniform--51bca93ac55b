module

public import Hilbert16.Flags.StationaryRules
public import Hilbert16.Insertion.Calibration

@[expose] public section

/-! Controlled real tests for arbitrary vanishing drift of the
independent free inputs. No smallness of the induced drift of
the dependent scales is required. -/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Insertion.System.Vicinity
open Flags Layout Elimination
variable {α β : Type} {D : System α} {q : β → Space D.f} {m : Ultrafilter β}
  (U : D.Vicinity q (m : Filter β)) (hD : D.Total)
include U hD

theorem tests (d : ℕ) :
    ∀ᶠ A in atTop, ∃ (B : ℝ) (T : D.M.Moving (m : Filter β) A B 2 2),
      (∀ x, T.stage d x ≤ 0) ∧
      (∀ᶠ x in (m : Filter β), T.b x = fun j _ => (D.bg j (q x).2:ℂ)) ∧
      (∃ M,∀ᶠ x in (m : Filter β),D.M.Holo B M (T.b x)) ∧
      ∀ᶠ x in (m : Filter β), ∀ i, (T.D x).scale i 0 = D.node i (q x) := by
  choose a ha he using fun i => hD (q i)
  have hu : D.Vicinity (read D.f ∘ a) (m : Filter β) := by
    rw [show read D.f ∘ a = q from funext he]
    exact U
  let G := (hu.motion (.of_forall ha)).layout (D.f.decided_ultra (m.map a))
  have h : G.SameRule D.M := ⟨rfl,rfl,rfl⟩
  let b := fun i x => D.bg i (q x).2
  have ht (i) : Tendsto (b i) (m : Filter β) (𝓝 (D.bg i U.c)) :=
    (D.bg_analytic _ _).continuousAt.tendsto.comp U.snd
  have hb (i) (_ : G.dep i) : b i =O[(m : Filter β)] fun _ => (1:ℝ) :=
    (ht i).isBigO_one ℝ
  let R := G.perturb tendsto_map b hb
  have hs (i) : R.Z i =ᶠ[(m : Filter β)] D.node i ∘ q := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : D.M.dep i
      · have hv : ∀ᶠ x in (m : Filter β), ∀ j, j < i → R.Z j x = D.node j (q x) := by
          refine eventually_all.mpr fun j => ?_
          by_cases hj : j < i
          · exact (ih j hj).mono fun _ h _ => h
          exact .of_forall fun _ h => (hj h).elim
        filter_upwards [hv] with x hv
        have hp := congrFun (R.eq_dep hi) x
        simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hp
        change R.F i x = (∑ j,D.M.coeff i j * R.Z j x) + D.bg i (q x).2 at hp
        change Real.exp (R.F i x) = D.node i (q x)
        rw [hp,D.dependent hi]
        refine congrArg (fun s => Real.exp (s + D.bg i (q x).2)) (Finset.sum_congr rfl fun j _ => ?_)
        by_cases hj : D.M.coeff i j = 0
        · simp [hj]
        rw [hv j ((D.M.coeff_le_child hj).trans_lt (D.M.child_lt hi))]
      refine (G.perturb_free tendsto_map b hb hi).trans (.of_forall fun x => ?_)
      exact ((D.spec i).2 _ (ha x)).symm.trans (congrArg _ (he x))
  let B := 10*(d:ℝ)+1
  let S : G.Ray (m : Filter β) := { R with
    height := fun _ => 1-B
    far := .inl tendsto_map
    backstep := B
    lower := Eventually.of_forall fun _ => by linarith
    real := fun _ _ _ => rfl
    bounded := R.bounded }
  obtain ⟨Y,hY⟩ := (finite_range (fun i => ‖D.bg i U.c‖+1)).bddAbove
  have hh : ∀ᶠ x in (m : Filter β), G.Holo (B+1) (max Y 0) (S.test x) := by
    filter_upwards [eventually_all.mpr fun i => (ht i).norm.eventually_le_const (lt_add_one _)] with x hx
    change G.Holo _ _ (fun i _ => (b i x:ℂ))
    refine ⟨fun _ _ _ _ => analyticAt_const,by simp,fun _ _ i _ => ?_,by simp⟩
    rw [Complex.norm_real]
    exact (hx i).trans ((hY (mem_range_self i)).trans (le_max_left _ _))
  obtain ⟨M,hM⟩ := G.exists_fixed
  filter_upwards [eventually_ge_atTop M] with A hA
  obtain ⟨T,_,hd,hT⟩ := hM.moving hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ S
    (fun _ => show -B < 1-B by linarith) tendsto_map hh
  refine ⟨B,h.moving T,?_,hT.mono (fun _ hx => hx.2),⟨max Y 0,?_⟩,?_⟩
  · intro x
    change T.d x + 10*d ≤ 0
    rw [hd]
    change 1-B + 10*d ≤ 0
    unfold B
    linarith
  · filter_upwards [hT,hh] with x hx hh
    change D.M.Holo _ _ (T.b x)
    rw [hx.2]
    have hh := hh.on_smaller (B' := B) (by linarith)
    exact ⟨hh.analytic,hh.symmetric,hh.bounded,hh.rate⟩
  filter_upwards [hT,eventually_all.mpr hs] with x hx hs i
  change Real.exp (D.M.realPath (T.a x) (T.b x) i 0) = _
  rw [← h.realPath,hx.1,hx.2]
  exact hs i

end Hilbert16.Insertion.System.Vicinity
