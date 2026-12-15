import SeedForm
namespace Distance.Catalog
set_option maxHeartbeats 32000000
set_option maxRecDepth 40000

theorem centralNine : checkPairs true 10 (changes 9)=true := by decide +kernel
end Distance.Catalog
