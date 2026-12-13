import Seven.Engine
/-! 由 Seven.Engine 的预编译模块执行，完全从初始参数重建。 -/
namespace Seven
theorem certificate : verify 10 = true := by native_decide
#print axioms certificate
end Seven
