# Loaded by /etc/bash.bashrc in the riscfree starter's container: a prompt that
# shows you are in the container. Ubuntu's ~/.bashrc sets PS1 after
# /etc/bash.bashrc, so set it just before each prompt instead, keeping whatever
# else PROMPT_COMMAND does (for example VS Code's shell integration).
riscfree_prompt() { PS1='(riscfree-starter) \w\$ '; }
case ";${PROMPT_COMMAND:-};" in
    *";riscfree_prompt;"*) ;;
    *) PROMPT_COMMAND="riscfree_prompt${PROMPT_COMMAND:+;$PROMPT_COMMAND}" ;;
esac
