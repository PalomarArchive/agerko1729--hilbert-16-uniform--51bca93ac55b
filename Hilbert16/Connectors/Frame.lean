module

public import Hilbert16.Connectors.Expansion
public import Hilbert16.Geometry

@[expose] public section

/-! The four orientation labels for regular connectors. -/

open Dulac

namespace Hilbert16.Connector

noncomputable section

variable {d : ℕ}

abbrev Label := Bool × Bool

def frame (l : Label) : Plane →L[ℝ] Plane :=
  (if l.2 then Geometry.axis l.1 else -Geometry.axis l.1).prod (Geometry.axis (!l.1))

theorem frame_bijective (l : Label) : Function.Bijective (frame l) := by
  rcases l with ⟨a,b⟩
  cases a <;> cases b <;> constructor
  all_goals first
    | (rintro ⟨x,y⟩ ⟨u,v⟩ e; simp_all [frame,Geometry.axis])
    | (rintro ⟨u,v⟩
       first
       | exact ⟨(u,v),rfl⟩
       | exact ⟨(v,u),rfl⟩
       | (refine ⟨(-u,v),?_⟩; solve | simp [frame,Geometry.axis])
       | exact ⟨(v,-u),by simp [frame,Geometry.axis]⟩)

def flip (p : Coeff d) : Coeff d := fun i => (-1)^i.1.val * p i

theorem val_flip (p : Coeff d) (x y : ℝ) : val (flip p) (-x,y) = val p (x,y) := by
  unfold val flip
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (-1:ℝ)^i.1.val * (-x)^i.1.val = x^i.1.val := by rw [← mul_pow]; simp
  change (-1:ℝ)^_ * p i * (-x)^_ * _ = _
  rw [mul_comm _ (p i),mul_assoc (p i),he]

def swap (p : Coeff d) : Coeff d := fun i => p i.swap

theorem val_swap (p : Coeff d) (x y : ℝ) : val (swap p) (y,x) = val p (x,y) := by
  have h := Equiv.sum_comp (Equiv.prodComm (Fin (d+1)) (Fin (d+1)))
    (fun i => p i * x^i.1.val * y^i.2.val)
  exact (Finset.sum_congr rfl (fun i _ => by
    change p i.swap * y^i.1.val * x^i.2.val = p i.swap * x^i.2.val * y^i.1.val
    ring)).trans h

def orient (l : Label) (p : Data d) : Data d :=
  let q := if l.1 then p else (swap p.2,swap p.1)
  if l.2 then q else ((-1:ℝ) • flip q.1,flip q.2)

theorem orient_field (l : Label) (p : Data d) (z : Plane) :
    system (orient l p) (frame l z) = frame l (system p z) := by
  rcases z with ⟨x,y⟩
  rcases l with ⟨a,b⟩
  cases a <;> cases b <;> simp [orient,frame,Geometry.axis,system,val_scale,val_flip,val_swap,
    -neg_smul,-one_smul]

theorem orient_positive {p : Data d} {z : Plane} {i : Bool}
    (h : Geometry.axis i (system p z) ≠ 0) :
    ∃ b : Bool, 0 < val (orient (i,b) p).1 (frame (i,b) z) := by
  have he (b : Bool) : val (orient (i,b) p).1 (frame (i,b) z) =
      (if b then Geometry.axis i else - Geometry.axis i) (system p z) :=
    congrArg Prod.fst (orient_field (i,b) p z)
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨false,by rw [he]; exact neg_pos.mpr h⟩
  exact ⟨true,by rw [he]; exact h⟩

theorem polynomial_system {P Q : Poly} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    ∃ p : Data d, system p = field P Q := by
  obtain ⟨u,hu⟩ := represent hp
  obtain ⟨v,hv⟩ := represent hq
  exact ⟨(u,v),funext fun _ => Prod.ext (hu _) (hv _)⟩

end
end Hilbert16.Connector
