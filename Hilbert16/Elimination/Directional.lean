module

public import Hilbert16.Elimination.Axis

@[expose] public section

/-!
# Contact order of the ordinary limiting germ

The case of no ordinary coordinates and that of a regular
ordinary equation are impossible for sequences of isolated zeros.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ} {A : B.Axis} {m : ℕ}

def Axis.Order (A : B.Axis) (g : B.Y → ℝ) (m : ℕ) : Prop :=
  analyticOrderAt (A.profile g) A.t = m

theorem Limits.direction_of_zero (h : B.Limits F g) (hn : ¬ g =ᶠ[𝓝 B.b] 0)
    (hz : g B.b = 0) : ∃ A : B.Axis, ∃ m : ℕ, A.Order g m := by
  cases hd : B.dim with
  | zero =>
    have : Subsingleton B.Y := Module.finrank_zero_iff.mp hd
    exact (hn (Eventually.of_forall fun v => (congrArg g (Subsingleton.elim v B.b)).trans hz)).elim
  | succ n =>
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] B.Y := ContinuousLinearEquiv.ofFinrankEq (by
      change Module.finrank ℝ B.Y = n+1 at hd
      rw [Module.finrank_prod,hd]; simp)
    let u := fun v => B.b + e v
    have he : u 0 = B.b := by simp [u]
    have ha : AnalyticAt ℝ (g ∘ u) 0 :=
      h.ordinary.comp_of_eq (analyticAt_const.add (e.analyticAt _)) he
    have ht : Tendsto (fun y => e.symm (y-B.b)) (𝓝 B.b) (𝓝 0) := by
      have hc : Continuous (fun y => e.symm (y-B.b)) := by fun_prop
      simpa only [sub_self,map_zero] using hc.tendsto B.b
    have hh : ¬ g ∘ u =ᶠ[𝓝 0] 0 := by
      intro hh
      apply hn
      filter_upwards [ht.eventually hh] with y hy
      simpa [u] using hy
    obtain ⟨v,m,_,hl,hr⟩ := Elimination.direction ha hh (by simp [he,hz])
    let A : B.Axis := ⟨_,v.trans e,B.b⟩
    have h₀ : A.coords B.b = 0 := by simp [Axis.coords,A]
    have ht : A.t = 0 := congrArg Prod.snd h₀
    have hb : A.b = 0 := congrArg Prod.fst h₀
    refine ⟨A,m,(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (A.analytic_profile h.ordinary)).mpr ?_⟩
    unfold Axis.profile
    rw [ht,hb]
    exact ⟨hl,hr⟩

theorem Limits.direction (h : B.Limits F g) (hn : ¬ g =ᶠ[𝓝 B.b] 0)
    (hi : B.Isolated F) : ∃ A : B.Axis, ∃ m : ℕ, A.Order g m :=
  h.direction_of_zero hn (h.zero hi)

namespace Axis

theorem analytic_field (A : B.Axis) (h : B.Limits F g) :
    ∀ᶠ z in A.rest.ranges ×ˢ 𝓝 A.t, AnalyticAt ℝ (A.field F) z :=
  (A.put_limit.eventually h.analytic).mono fun z hz => hz.comp (A.analytic z)

theorem Order.data (ho : A.Order g m) (h : B.Limits F g) :
    jet (A.profile g) A.t m ≠ 0 ∧
      ∀ k < m, Tendsto (vertical (A.field F) k) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := by
  obtain ⟨hl,ht⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (A.analytic_profile h.ordinary)).mp ho
  refine ⟨ht,fun j hj => ?_⟩
  have hv := A.vertical_limit h j
  rwa [jet,hl _ hj] at hv

abbrev Contacts (A : B.Axis) (F : B.Scalar) (m : ℕ) := Contact A.rest.ranges (A.field F) A.t m

theorem Order.contacts (ho : A.Order g m) (h : B.Limits F g) (hm : 2 ≤ m) :
    Nonempty (A.Contacts F m) :=
  exists_contact hm (ho.data h).1 (A.analytic_field h) (A.vertical_limit h m) (ho.data h).2

theorem Order.two_le (ho : A.Order g m) (h : B.Limits F g) (hi : B.Isolated F) : 2 ≤ m := by
  obtain ⟨ht,hl⟩ := ho.data h
  by_contra! hn
  interval_cases m
  · apply ht
    rw [jet,iteratedDeriv_zero,profile,show (A.b,A.t) = A.coords B.b from rfl,read_coords]
    exact h.zero hi
  · have hc := Elimination.contact one_pos ht (A.analytic_field h) (A.vertical_limit h 1)
      (hl 0 one_pos)
    rw [Nat.sub_self,vertical_zero] at hc
    obtain ⟨C⟩ := hc
    let H := A.field F ∘ C.centre
    have hv := A.isolated hi
    have hz : Tendsto (fun i => A.field F (A.rest.atHit i,A.z i)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hv.mono fun _ hi => hi.1.symm)
    have he := C.anchor A.rest.hits A.z_limit hz
    have hh : A.rest.Isolated H := by
      filter_upwards [hv,he] with i hi he
      rw [hi.1] at he
      exact C.isolated_centre he.1 (show C.restore (A.rest.atHit i,0) ∈ _ by rwa [he.2])
    apply Identical.not_isolated _ hh
    filter_upwards [he,hv] with i he hi
    rw [hi.1] at he
    have hc : ContinuousAt (fun u : B.X × A.E => (u,(0:ℝ))) (A.rest.atHit i) :=
      continuousAt_id.prodMk continuousAt_const
    exact (hc.eventually (C.box.openSet.eventually_mem he.1)).mono fun _ hu => C.apply_restore hu

end Axis
end Hilbert16.Elimination.Box
