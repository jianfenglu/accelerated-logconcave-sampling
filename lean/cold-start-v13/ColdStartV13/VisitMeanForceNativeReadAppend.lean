import ColdStartV13.VisitMeanForceLeafDirection

/-! Exact prefix split of the native row bank: the final grid
reads the real observed parent center and the last original raw
pair at its own radius, not a copy of the endpoint draw. -/
namespace ColdStartV13.VisitMeanForceNativeReadAppend
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackRawObservedEquation ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
noncomputable section
variable {d n:ℕ}
local notation "X"=>V (Fin d)

theorem exact_append (R:Radii n) (P:Program X n) {r:ℝ} (hr:0<r)
    (c b:ℝ) (f:X×(X×X)→X×X) (x:X) (u:Array X (n+1)):
    nativeRead (.append R r hr) (.block P c b f) (x,u)=
      (nativeRead R P (x,u.1),(leafCenter P x u.1,r • u.2)):=by
  have hObs:(observedArray (.block P c b f) (x,u)).1=observedArray P (x,u.1):=rfl
  have hC: center (scaled R P) (pack x (forward R (observedArray P (x,u.1))))=
      leafCenter P x u.1:=by
    rw [pack_forward,(center_and_chart_conjugate R P).1]
    exact (center_eq P x (observedArray P (x,u.1))).symm
  simp only [nativeRead,routed,ContinuousLinearMap.comp_apply,←routed_exact]
  change (readInputs (scaled R P) x (forward R u.1)
          (forward R (observedArray (.block P c b f) (x,u)).1),
      (center (scaled R P) (pack x (forward R (observedArray (.block P c b f) (x,u)).1)),r • u.2))=_
  rw [hObs,hC]

end
end ColdStartV13.VisitMeanForceNativeReadAppend
#print axioms ColdStartV13.VisitMeanForceNativeReadAppend.exact_append
