import ColdStartV13.VisitCoefficientEarlierCenters
import ColdStartV13.VisitCoefficientHSContraction
import ColdStartV13.ImplicitRowBlockLift
/-! Extraction of W/G of the current literal physical row from the full
coefficient array. Its center coordinate is zero (the earlier center is held
fixed), and both projected coefficient columns consist only of the active G. -/
namespace ColdStartV13.VisitCoefficientBlockExtraction
open Finset WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GaussianSobolev (V basisDir)
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d
local notation "W" => V (Option Bool×Fin d)

def localP (j : Fin (size p H)) : Y→L[ℝ]W :=
  (includeBlock (some false)).comp (readBlock (noise j).castSucc)+
    (includeBlock (some true)).comp (readBlock (active j).castSucc)

def initialP (p H d : ℕ) : ArraySpace (Total p H+1) d→L[ℝ]V (Bool×Fin d) :=
  (includeBlock true).comp (readBlock ((0:Fin (Total p H)).castSucc))

theorem localP_read (j : Fin (size p H)) (x : Y) :
    projectBlock (some false) (localP j x) = readBlock (noise j).castSucc x ∧
    projectBlock (some true) (localP j x) = readBlock (active j).castSucc x ∧
    projectBlock none (localP j x)=0 := by
  constructor
  · ext i; simp [localP,includeBlock_apply]
  constructor <;> ext i <;> simp [localP,includeBlock_apply]

theorem localP_lift (j : Fin (size p H)) (h : Fin (Total p H+1)→ℝ) (v : X) :
    localP j (lift h v) = h (noise j).castSucc • includeBlock (some false) v+
      h (active j).castSucc • includeBlock (some true) v := by
  have hh (i : Fin (Total p H+1)) : readBlock i (lift h v) = h i • v := by
    ext k; rfl
  simp [localP,hh]

theorem initialP_lift (h : Fin (Total p H+1)→ℝ) (v : X) :
    initialP p H d (lift h v) = h ((0:Fin (Total p H)).castSucc) • includeBlock true v := by
  have hh (i : Fin (Total p H+1)) : readBlock i (lift h v) = h i • v := by
    ext k;rfl
  simp [initialP,hh]

theorem noise_ne_active (j : Fin (size p H)) : noise j≠active j := by
  intro h
  have h := congrArg Fin.val h
  simp only [noise,active,Fin.val_succ,Fin.val_natAdd,Fin.val_castAdd] at h
  have hj := j.isLt
  omega

theorem local_actual (ζ : Reduction p H) (j : Fin (size p H)) (β s θ : ℝ) (v : X) :
    let a := localRetained ζ j s θ
    let h := localDirection ζ j s
    localP j (lift (full β a) v) = (θ*(s*reduced p H ζ j)) • includeBlock (some true) v ∧
    localP j (lift (tangent β a h) v) = (s*reduced p H ζ j) • includeBlock (some true) v := by
  intro a h
  have hn := noise_ne_active j
  have h0 : bare p H ζ (noise j)=0 := by
    unfold bare noise
    simp only [Fin.cases_succ,Fin.addCases_right]
  simp only [localP_lift,full,tangent,Fin.lastCases_castSucc,a,h,localRetained,localDirection,
    hn,ite_false,ite_true,retained,h0,active_read,mul_zero,zero_smul,zero_add,and_self]

theorem initial_actual (ζ : Reduction p H) (β s : ℝ) (v : X) :
    let a := retained p H ζ s
    initialP p H d (lift (full β a) v) = s • includeBlock true v ∧
    initialP p H d (lift (tangent β a (bare p H ζ)) v) = includeBlock true v := by
  intro a
  simp only [initialP_lift,full,tangent,Fin.lastCases_castSucc,a,retained,bare,Fin.cases_zero,mul_one,one_smul,and_self]

theorem local_energy (j : Fin (size p H)) (x : Y) :
    ‖localP j x‖^2 = (∑ k : Fin d,x ((noise j).castSucc,k)^2)+(∑ k : Fin d,x ((active j).castSucc,k)^2) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  change (∑ o,∑ k : Fin d,(projectBlock o (localP j x) k)^2)=_
  rw [Fintype.sum_option,Fintype.sum_bool]
  obtain ⟨hW,hG,h0⟩ := localP_read j x
  simp only [hW,hG,h0,PiLp.zero_apply,zero_pow (by decide : (2:ℕ)≠0),sum_const_zero,zero_add,readBlock_apply]
  ring

theorem localP_norm (j : Fin (size p H)) : ‖localP (d:=d) j‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [local_energy,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  let a := (noise j).castSucc
  let b := (active j).castSucc
  have hne : a≠b := fun he => noise_ne_active j (Fin.castSucc_injective _ he)
  let u := fun (i : Fin (Total p H+1)) => ∑ k : Fin d,x (i,k)^2
  have hsub : ({a,b}:Finset (Fin (Total p H+1))) ⊆ univ := subset_univ _
  have hh := sum_le_sum_of_subset_of_nonneg (f:=u) hsub (fun i _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  simpa only [sum_pair hne] using hh

end
end ColdStartV13.VisitCoefficientBlockExtraction
#print axioms ColdStartV13.VisitCoefficientBlockExtraction.local_actual
#print axioms ColdStartV13.VisitCoefficientBlockExtraction.initial_actual
#print axioms ColdStartV13.VisitCoefficientBlockExtraction.localP_norm
