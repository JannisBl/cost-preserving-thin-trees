module

public import ThinTrees.GLS
public import ThinTrees.SmallBall

@[expose] public section

namespace ThinTrees.Marginal

/-- Instantiate the adaptive ellipsoid controller with the Cramer bound
for feasible rational systems. No extra feasibility oracle is needed. -/
noncomputable def checkedEllipsoid : Ellipsoid := GLS.controller 8 smallBall

theorem checkedEllipsoid_exponent : checkedEllipsoid.exponent = 34 := rfl

end ThinTrees.Marginal
