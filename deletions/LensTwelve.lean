import Lenses
namespace Distance.Catalog
set_option maxRecDepth 60000
set_option maxHeartbeats 42000000
set_option Elab.async false
theorem small12 : screen 2 12 false [7,8,9]=true := by decide +kernel
theorem edge12 : screen 2 12 true [6,7]=true := by decide +kernel
end Distance.Catalog
