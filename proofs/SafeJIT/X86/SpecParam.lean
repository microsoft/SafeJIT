import SafeJIT.Holds
import SafeJIT.Sep.Model.Heap

/-! On x86, specifications are parametric in the JIT model: `JitModel` is a
specification parameter (like `EngineGS`), so `foo_spec.Stmt` takes the model as an
argument instead of quantifying over it. The JIT's own specifications are proved for
`x86Jit`, and the top-level theorem instantiates the model with it. Every module that
states or proves a specification imports this one. -/

attribute [spec_param] SafeJIT.Sep.JitModel
