import LinuxUserProofs.Generated.Walk

set_option Elab.async false

#genpair_user X86.Instructions.MOV_CR_GPR64_CR LinuxUserProofs.Generated.movcr_user
#gpclosure X86.Helpers.Fetch_And_Execute
#genpair_fix X86.Helpers.Handle_Exception
#genpair X86.Helpers.Step

#genpair_diag X86.Helpers.Step
